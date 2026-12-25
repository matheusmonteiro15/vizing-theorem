module

public import VizingTheorem.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Proof of Vizing's Theorem (1964)

Proves `vizing_theorem`: for every finite simple graph $G$,
$\Delta(G) \le \chi'(G) \le \Delta(G) + 1$.

## Architecture

1. **Lower bound** (`maxDegree_le_chromaticIndex`): edges incident to a maximum-degree
   vertex are pairwise adjacent and must receive distinct colors.
2. **Kempe chains in degree-$\le 2$ subgraphs** (`kempe_at_most_one_other_endpoint`):
   if $\deg_H(v) \le 2$ for all $v$ and $\deg_H(x) \le 1$, any two simple paths starting at
   $x$ agree on their common prefix, so at most one vertex $y \ne x$ reachable from $x$ can
   satisfy $\deg_H(y) \le 1$.
3. **Partial edge colorings, Kempe swaps, and Vizing fans** (`extend_of_fan_free`,
   `exists_maximal_fan`, `extend_one_edge`): starting from the empty coloring with
   $\Delta(G) + 1$ colors, each uncolored edge is colored by building a maximal Vizing fan,
   performing at most one Kempe swap, and inductively shifting the fan.
-/

@[expose] public section

open SimpleGraph Finset

namespace VizingTheorem

/-! ### 1. Lower bound: $\Delta(G) \le \chi'(G)$ -/

lemma maxDegree_le_of_edgeColorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (h : G.EdgeColorable n) :
    G.maxDegree ≤ n := by
  obtain ⟨c, hc⟩ := h
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← G.card_neighborFinset_eq_degree]
    let f : {u // u ∈ G.neighborFinset v} → Fin n := fun u =>
      c ⟨s(v, u.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.1).mp u.2)⟩
    have hf : Function.Injective f := by
      intro u₁ u₂ heq
      by_contra hne
      have hval : u₁.1 ≠ u₂.1 := fun h1 => hne (Subtype.ext h1)
      have he_ne : (⟨s(v, u₁.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u₁.1).mp u₁.2)⟩ :
          G.edgeSet) ≠
          ⟨s(v, u₂.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u₂.1).mp u₂.2)⟩ := by
        intro hsym
        have h1 : s(v, u₁.1) = s(v, u₂.1) := congrArg Subtype.val hsym
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, h⟩ | ⟨hvu, _⟩
        · exact hval h
        · have h2 := (G.mem_neighborFinset v u₂.1).mp u₂.2
          rw [← hvu] at h2
          exact G.loopless.irrefl v h2
      have hadj : EdgesAdjacent s(v, u₁.1) s(v, u₂.1) :=
        ⟨v, Sym2.mem_mk_left v u₁.1, Sym2.mem_mk_left v u₂.1⟩
      exact hc _ _ he_ne hadj heq
    have hcard := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_coe, Fintype.card_fin] at hcard
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hmax : G.maxDegree = 0 := by
      rw [SimpleGraph.maxDegree]
      simp [Finset.univ_eq_empty]
    omega

lemma edgeColorable_card_edgeFinset' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.EdgeColorable G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card]
  refine ⟨fun e => Fintype.equivFin G.edgeSet e, fun _ _ hef _ => ?_⟩
  exact (Fintype.equivFin G.edgeSet).injective.ne hef

lemma maxDegree_le_chromaticIndex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.chromaticIndex := by
  have hne : {n | G.EdgeColorable n}.Nonempty := ⟨_, edgeColorable_card_edgeFinset' G⟩
  exact maxDegree_le_of_edgeColorable G (Nat.sInf_mem hne)

/-! ### 2. Kempe paths in degree-$\le 2$ graphs -/

section DegreeTwoPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a graph `H` where every vertex has degree `≤ 2` and `x` has degree `≤ 1`, any two simple
paths starting at `x` agree on their common prefix. -/
lemma isPath_getVert_eq_of_deg_le_two (H : SimpleGraph V) [DecidableRel H.Adj] {x u w : V}
    (hdeg : ∀ v, H.degree v ≤ 2) (hdegx : H.degree x ≤ 1)
    {p : H.Walk x u} {q : H.Walk x w} (hp : p.IsPath) (hq : q.IsPath) :
    ∀ m : ℕ, m ≤ p.length → m ≤ q.length → p.getVert m = q.getVert m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmp hmq
    match m with
    | 0 => simp
    | 1 =>
      have hadj1 : H.Adj x (p.getVert 1) := by
        simpa using p.adj_getVert_succ (show 0 < p.length by omega)
      have hadj2 : H.Adj x (q.getVert 1) := by
        simpa using q.adj_getVert_succ (show 0 < q.length by omega)
      by_contra hne
      have hsub : ({p.getVert 1, q.getVert 1} : Finset V) ⊆ H.neighborFinset x := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (H.mem_neighborFinset x _).mpr hadj1
        · exact (H.mem_neighborFinset x _).mpr hadj2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne, H.card_neighborFinset_eq_degree] at hcard
      omega
    | k + 2 =>
      have h0 : p.getVert k = q.getVert k := ih k (by omega) (by omega) (by omega)
      have h1 : p.getVert (k + 1) = q.getVert (k + 1) :=
        ih (k + 1) (by omega) (by omega) (by omega)
      set a := p.getVert k
      set b := p.getVert (k + 1)
      have hab : H.Adj b a := (p.adj_getVert_succ (show k < p.length by omega)).symm
      have hbp : H.Adj b (p.getVert (k + 2)) := p.adj_getVert_succ (show k + 1 < p.length by omega)
      have hbq : H.Adj b (q.getVert (k + 2)) := by
        rw [h1]
        exact q.adj_getVert_succ (show k + 1 < q.length by omega)
      have hpa : p.getVert (k + 2) ≠ a := by
        intro heq
        have hnd := hp.support_nodup
        have hlen := p.length_support
        have h1' : p.support[k] = a := p.getVert_eq_support_getElem (by omega) |>.symm
        have h2' : p.support[k + 2] = p.getVert (k + 2) :=
          p.getVert_eq_support_getElem (by omega) |>.symm
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp (h2'.trans (heq.trans h1'.symm))
        omega
      have hqa : q.getVert (k + 2) ≠ a := by
        intro heq
        have hnd := hq.support_nodup
        have hqlen := q.length_support
        have h1' : q.support[k]'(by omega) = a := by
          rw [h0]; exact (q.getVert_eq_support_getElem (by omega)).symm
        have h2' : q.support[k + 2]'(by omega) = q.getVert (k + 2) :=
          (q.getVert_eq_support_getElem (by omega)).symm
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp (h2'.trans (heq.trans h1'.symm))
        omega
      by_contra hne
      have hsub : ({a, p.getVert (k + 2), q.getVert (k + 2)} : Finset V) ⊆ H.neighborFinset b := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (H.mem_neighborFinset b _).mpr hab
        · exact (H.mem_neighborFinset b _).mpr hbp
        · exact (H.mem_neighborFinset b _).mpr hbq
      have hcard := Finset.card_le_card hsub
      have h3 : ({a, p.getVert (k + 2), q.getVert (k + 2)} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hpa.symm, hqa.symm]
      rw [h3, H.card_neighborFinset_eq_degree] at hcard
      have := hdeg b
      omega

/-- In a graph `H` of maximum degree `≤ 2` with `H.degree x ≤ 1`, at most one vertex `y ≠ x`
reachable from `x` has `H.degree y ≤ 1`. -/
lemma kempe_at_most_one_other_endpoint (H : SimpleGraph V) [DecidableRel H.Adj] {x y₁ y₂ : V}
    (hdeg : ∀ v, H.degree v ≤ 2) (hdegx : H.degree x ≤ 1)
    (hy₁_ne : y₁ ≠ x) (hy₂_ne : y₂ ≠ x)
    (hr₁ : H.Reachable x y₁) (hr₂ : H.Reachable x y₂)
    (hdeg₁ : H.degree y₁ ≤ 1) (hdeg₂ : H.degree y₂ ≤ 1) :
    y₁ = y₂ := by
  obtain ⟨w₁⟩ := hr₁
  obtain ⟨w₂⟩ := hr₂
  let p := w₁.toPath
  let q := w₂.toPath
  have hp : p.val.IsPath := p.property
  have hq : q.val.IsPath := q.property
  have haux : ∀ {u w : V} (p' : H.Walk x u) (q' : H.Walk x w),
      p'.IsPath → q'.IsPath → u ≠ x → H.degree u ≤ 1 → p'.length ≤ q'.length → u = w := by
    intro u w p' q' hp' hq' hu_ne hdegu hlen
    by_cases heq : p'.length = q'.length
    · have hget := isPath_getVert_eq_of_deg_le_two H hdeg hdegx hp' hq' p'.length le_rfl hlen
      rw [p'.getVert_length, heq, q'.getVert_length] at hget
      exact hget
    · exfalso
      have hlt : p'.length < q'.length := lt_of_le_of_ne hlen heq
      have hpos : 1 ≤ p'.length := by
        by_contra h0
        have hl0 : p'.length = 0 := by omega
        have hux : x = u := by
          have := p'.getVert_length
          rw [hl0, p'.getVert_zero] at this
          exact this
        exact hu_ne hux.symm
      set m := p'.length - 1
      have hm1 : m + 1 = p'.length := by omega
      have hprev : p'.getVert m = q'.getVert m :=
        isPath_getVert_eq_of_deg_le_two H hdeg hdegx hp' hq' m (by omega) (by omega)
      have hcur : p'.getVert (m + 1) = q'.getVert (m + 1) :=
        isPath_getVert_eq_of_deg_le_two H hdeg hdegx hp' hq' (m + 1) (by omega) (by omega)
      have hu_eq : q'.getVert (m + 1) = u := by rw [← hcur, hm1, p'.getVert_length]
      have hadj_prev : H.Adj u (q'.getVert m) := by
        rw [← hu_eq]
        exact (q'.adj_getVert_succ (by omega)).symm
      have hadj_next : H.Adj u (q'.getVert (m + 2)) := by
        rw [← hu_eq]
        exact q'.adj_getVert_succ (by omega)
      have hne_pn : q'.getVert m ≠ q'.getVert (m + 2) := by
        intro hsame
        have hqlen := q'.length_support
        have h1' : q'.support[m]'(by omega) = q'.getVert m :=
          (q'.getVert_eq_support_getElem (by omega)).symm
        have h2' : q'.support[m + 2]'(by omega) = q'.getVert (m + 2) :=
          (q'.getVert_eq_support_getElem (by omega)).symm
        have hidx := (List.Nodup.getElem_inj_iff hq'.support_nodup).mp
          (h1'.trans (hsame.trans h2'.symm))
        omega
      have hsub : ({q'.getVert m, q'.getVert (m + 2)} : Finset V) ⊆ H.neighborFinset u := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (H.mem_neighborFinset u _).mpr hadj_prev
        · exact (H.mem_neighborFinset u _).mpr hadj_next
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne_pn, H.card_neighborFinset_eq_degree] at hcard
      omega
  by_cases hle : p.val.length ≤ q.val.length
  · exact haux p.val q.val hp hq hy₁_ne hdeg₁ hle
  · exact (haux q.val p.val hq hp hy₂_ne hdeg₂ (by omega)).symm

end DegreeTwoPaths

/-! ### 3. Partial edge colorings, Kempe swaps, and Vizing fans -/

/-- A proper partial edge coloring of `G` with `k` colors, represented symmetrically on `V × V`. -/
structure PartialColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  col : V → V → Option (Fin k)
  symm : ∀ u v, col u v = col v u
  of_some : ∀ u v c, col u v = some c → G.Adj u v
  proper : ∀ u v w c, col u v = some c → col u w = some c → v = w

namespace PartialColoring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- Color `c` is free (unused) at vertex `v`. -/
def freeAt (f : PartialColoring G k) (v : V) (c : Fin k) : Prop :=
  ∀ w, f.col v w ≠ some c

/-- The set of colored ordered pairs `(u, v)`. -/
def coloredPairs (f : PartialColoring G k) : Finset (V × V) :=
  Finset.univ.filter fun p => (f.col p.1 p.2).isSome

/-- Empty partial coloring. -/
def empty (G : SimpleGraph V) (k : ℕ) : PartialColoring G k where
  col _ _ := none
  symm _ _ := rfl
  of_some _ _ _ h := by cases h
  proper _ _ _ _ h := by cases h

omit [DecidableEq V] in
/-- With `G.maxDegree + 1` colors, every vertex has a free color. -/
lemma exists_free_color [DecidableRel G.Adj] (f : PartialColoring G (G.maxDegree + 1)) (v : V) :
    ∃ c : Fin (G.maxDegree + 1), f.freeAt v c := by
  classical
  let used : Finset (Fin (G.maxDegree + 1)) :=
    Finset.univ.filter fun c => ∃ w, f.col v w = some c
  let pick : {c // c ∈ used} → {w // w ∈ G.neighborFinset v} := fun c =>
    let h := (Finset.mem_filter.mp c.2).2
    ⟨Classical.choose h, (G.mem_neighborFinset v _).mpr (f.of_some v _ c.1 (Classical.choose_spec h))⟩
  have hpick_inj : Function.Injective pick := by
    intro c₁ c₂ heq
    apply Subtype.ext
    have hw : (pick c₁).1 = (pick c₂).1 := congrArg Subtype.val heq
    have h1 := Classical.choose_spec (Finset.mem_filter.mp c₁.2).2
    have h2 := Classical.choose_spec (Finset.mem_filter.mp c₂.2).2
    have : some c₁.1 = some c₂.1 := h1.symm.trans ((congrArg (f.col v) hw).trans h2)
    exact Option.some.inj this
  have hcard : used.card ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    have := Fintype.card_le_of_injective pick hpick_inj
    rwa [Fintype.card_coe, Fintype.card_coe] at this
  have hlt : used.card < Fintype.card (Fin (G.maxDegree + 1)) := by
    rw [Fintype.card_fin]
    have := G.degree_le_maxDegree v
    omega
  have hne : used ≠ Finset.univ := by
    intro hu; rw [hu, Finset.card_univ] at hlt; omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show used.card < (Finset.univ : Finset (Fin (G.maxDegree + 1))).card by
      rwa [Finset.card_univ])
  refine ⟨c, fun w hw => hc ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨w, hw⟩⟩

/-- Set (or recolor) a single edge `{x, y}` to color `c`. -/
def setEdge (f : PartialColoring G k) (x y : V) (c : Fin k) (hxy : G.Adj x y)
    (hx : ∀ w, w ≠ y → f.col x w ≠ some c) (hy : ∀ w, w ≠ x → f.col y w ≠ some c) :
    PartialColoring G k where
  col u v := if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then some c else f.col u v
  symm u v := by
    by_cases h1 : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have h2 : (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by tauto
      simp [h1, h2, f.symm u v]
  of_some u v a ha := by
    by_cases h1 : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
    · simp only [h1, ↓reduceIte] at ha
      exact f.of_some u v a ha
  proper u v w a hv hw := by
    by_cases h1 : (u = x ∧ v = y) ∨ (u = y ∧ v = x) <;>
    by_cases h2 : (u = x ∧ w = y) ∨ (u = y ∧ w = x)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
      · rfl
      · exact absurd h3 (G.ne_of_adj hxy)
      · exact absurd h3.symm (G.ne_of_adj hxy)
      · rfl
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hv
      simp only [h2, ↓reduceIte] at hw
      subst hv
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hw (hx w (fun hwy => h2 (Or.inl ⟨rfl, hwy⟩)))
      · exact absurd hw (hy w (fun hwx => h2 (Or.inr ⟨rfl, hwx⟩)))
    · simp only [h1, ↓reduceIte] at hv
      simp only [h2, ↓reduceIte, Option.some.injEq] at hw
      subst hw
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hv (hx v (fun hvy => h1 (Or.inl ⟨rfl, hvy⟩)))
      · exact absurd hv (hy v (fun hvx => h1 (Or.inr ⟨rfl, hvx⟩)))
    · simp only [h1, ↓reduceIte] at hv
      simp only [h2, ↓reduceIte] at hw
      exact f.proper u v w a hv hw

/-- The bicolored subgraph of edges colored `a` or `b`. -/
def kempeGraph (f : PartialColoring G k) (a b : Fin k) : SimpleGraph V where
  Adj u v := f.col u v = some a ∨ f.col u v = some b
  symm := ⟨fun u v h => by rwa [f.symm v u]⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> exact G.loopless.irrefl u (f.of_some u u _ h)⟩

/-- Swap colors `a` and `b` on an optional color. -/
def swapOpt (a b : Fin k) : Option (Fin k) → Option (Fin k)
  | some c => if c = a then some b else if c = b then some a else some c
  | none => none

lemma swapOpt_involutive (a b : Fin k) (o : Option (Fin k)) :
    swapOpt a b (swapOpt a b o) = o := by
  cases o with
  | none => rfl
  | some c =>
    dsimp only [swapOpt]
    split_ifs <;> simp_all

lemma swapOpt_isSome (a b : Fin k) (o : Option (Fin k)) :
    (swapOpt a b o).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some c =>
    dsimp only [swapOpt]
    split_ifs <;> rfl

/-- Every vertex has degree `≤ 2` in `kempeGraph`. -/
lemma kempeGraph_degree_le_two
    (f : PartialColoring G k) (a b : Fin k) [DecidableRel (f.kempeGraph a b).Adj] (v : V) :
    (f.kempeGraph a b).degree v ≤ 2 := by
  classical
  let sA := Finset.univ.filter fun w => f.col v w = some a
  let sB := Finset.univ.filter fun w => f.col v w = some b
  have hsub : (f.kempeGraph a b).neighborFinset v ⊆ sA ∪ sB := by
    intro w hw
    have hadj := ((f.kempeGraph a b).mem_neighborFinset v w).mp hw
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sA, sB]
    exact hadj
  have hsA : sA.card ≤ 1 := Finset.card_le_one.mpr fun u hu w hw =>
    f.proper v u w a (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hsB : sB.card ≤ 1 := Finset.card_le_one.mpr fun u hu w hw =>
    f.proper v u w b (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le sA sB)
  rw [(f.kempeGraph a b).card_neighborFinset_eq_degree] at hle
  omega

omit [DecidableEq V] in
/-- If color `a` (or `b`) is free at `v`, then `v` has degree `≤ 1` in `kempeGraph a b`. -/
lemma kempeGraph_degree_le_one_of_free_left
    (f : PartialColoring G k) (a b : Fin k) [DecidableRel (f.kempeGraph a b).Adj]
    {v : V} (hf : f.freeAt v a) :
    (f.kempeGraph a b).degree v ≤ 1 := by
  rw [← (f.kempeGraph a b).card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun u hu w hw => ?_
  have hu' := ((f.kempeGraph a b).mem_neighborFinset v u).mp hu
  have hw' := ((f.kempeGraph a b).mem_neighborFinset v w).mp hw
  have hua : f.col v u = some b := hu'.resolve_left (hf u)
  have hwa : f.col v w = some b := hw'.resolve_left (hf w)
  exact f.proper v u w b hua hwa

omit [DecidableEq V] in
lemma kempeGraph_degree_le_one_of_free_right
    (f : PartialColoring G k) (a b : Fin k) [DecidableRel (f.kempeGraph a b).Adj]
    {v : V} (hf : f.freeAt v b) :
    (f.kempeGraph a b).degree v ≤ 1 := by
  rw [← (f.kempeGraph a b).card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun u hu w hw => ?_
  have hu' := ((f.kempeGraph a b).mem_neighborFinset v u).mp hu
  have hw' := ((f.kempeGraph a b).mem_neighborFinset v w).mp hw
  have hua : f.col v u = some a := hu'.resolve_right (hf u)
  have hwa : f.col v w = some a := hw'.resolve_right (hf w)
  exact f.proper v u w a hua hwa

/-- Kempe swap of colors `a` and `b` on the connected component of `x` in `kempeGraph a b`. -/
noncomputable def kempeSwap (f : PartialColoring G k) (x : V) (a b : Fin k) :
    PartialColoring G k :=
  open Classical in
  { col := fun u v =>
      if (f.kempeGraph a b).Reachable x u then swapOpt a b (f.col u v) else f.col u v
    symm := fun u v => by
      by_cases hab : f.col u v = some a ∨ f.col u v = some b
      · have hadj : (f.kempeGraph a b).Adj u v := hab
        have hiff : (f.kempeGraph a b).Reachable x u ↔ (f.kempeGraph a b).Reachable x v :=
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        by_cases hu : (f.kempeGraph a b).Reachable x u
        · have hv : (f.kempeGraph a b).Reachable x v := hiff.mp hu
          simp [hu, hv, f.symm u v]
        · have hv : ¬ (f.kempeGraph a b).Reachable x v := fun h => hu (hiff.mpr h)
          simp [hu, hv, f.symm u v]
      · have hfix : swapOpt a b (f.col u v) = f.col u v := by
          cases h : f.col u v with
          | none => rfl
          | some c =>
            have hca : c ≠ a := fun hc => hab (Or.inl (by rw [h, hc]))
            have hcb : c ≠ b := fun hc => hab (Or.inr (by rw [h, hc]))
            simp [swapOpt, hca, hcb]
        rw [f.symm u v] at hfix ⊢
        split_ifs <;> simp [hfix]
    of_some := fun u v c hc => by
      split_ifs at hc with hu
      · have hsome : (f.col u v).isSome = true := by
          rw [← swapOpt_isSome a b, hc]; rfl
        obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hsome
        exact f.of_some u v c₀ hc₀
      · exact f.of_some u v c hc
    proper := fun u v w c hv hw => by
      split_ifs at hv hw with hu
      · have hv' : f.col u v = swapOpt a b (some c) := by
          rw [← swapOpt_involutive a b (f.col u v), hv]
        have hw' : f.col u w = swapOpt a b (some c) := by
          rw [← swapOpt_involutive a b (f.col u w), hw]
        have hsome : (swapOpt a b (some c)).isSome = true := by rw [swapOpt_isSome]; rfl
        obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hsome
        rw [hc₀] at hv' hw'
        exact f.proper u v w c₀ hv' hw'
      · exact f.proper u v w c hv hw }

omit [DecidableEq V] in
lemma kempeSwap_coloredPairs (f : PartialColoring G k) (x : V) (a b : Fin k) :
    (f.kempeSwap x a b).coloredPairs = f.coloredPairs := by
  classical
  ext ⟨u, v⟩
  simp only [coloredPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : ((f.kempeSwap x a b).col u v).isSome = (f.col u v).isSome := by
    dsimp only [kempeSwap]
    split_ifs
    · exact swapOpt_isSome a b (f.col u v)
    · rfl
  rw [h]

omit [Fintype V] [DecidableEq V] in
lemma kempeSwap_col_of_not_reachable (f : PartialColoring G k) (x : V) (a b : Fin k)
    {u : V} (hu : ¬ (f.kempeGraph a b).Reachable x u) (v : V) :
    (f.kempeSwap x a b).col u v = f.col u v := by
  classical
  simp [kempeSwap, hu]

omit [Fintype V] [DecidableEq V] in
lemma kempeSwap_col_of_ne (f : PartialColoring G k) (x : V) (a b : Fin k)
    {u v : V} {c : Fin k} (hca : c ≠ a) (hcb : c ≠ b) :
    (f.kempeSwap x a b).col u v = some c ↔ f.col u v = some c := by
  classical
  simp only [kempeSwap]
  split_ifs with hu
  · constructor
    · intro h
      have h1 : f.col u v = swapOpt a b (some c) := by
        rw [← swapOpt_involutive a b (f.col u v), h]
      simpa [swapOpt, hca, hcb] using h1
    · intro h
      rw [h]
      simp [swapOpt, hca, hcb]
  · rfl

omit [Fintype V] [DecidableEq V] in
lemma kempeSwap_freeAt_of_reachable_left (f : PartialColoring G k) (x : V) (a b : Fin k)
    (hab : a ≠ b) {v : V} (hv : (f.kempeGraph a b).Reachable x v) (hf : f.freeAt v a) :
    (f.kempeSwap x a b).freeAt v b := by
  classical
  intro w hw
  simp only [kempeSwap, hv, ↓reduceIte] at hw
  have h1 : f.col v w = swapOpt a b (some b) := by
    rw [← swapOpt_involutive a b (f.col v w), hw]
  simp only [swapOpt, hab.symm, ↓reduceIte] at h1
  exact hf w h1

omit [Fintype V] [DecidableEq V] in
lemma kempeSwap_freeAt_of_reachable_right (f : PartialColoring G k) (x : V) (a b : Fin k)
    {v : V} (hv : (f.kempeGraph a b).Reachable x v) (hf : f.freeAt v b) :
    (f.kempeSwap x a b).freeAt v a := by
  classical
  intro w hw
  simp only [kempeSwap, hv, ↓reduceIte] at hw
  have h1 : f.col v w = swapOpt a b (some a) := by
    rw [← swapOpt_involutive a b (f.col v w), hw]
  simp only [swapOpt, ↓reduceIte] at h1
  exact hf w h1

/-- A Vizing fan at vertex `x` for partial coloring `f`. -/
structure IsFan (f : PartialColoring G k) (x : V) (L : List V) : Prop where
  nonempty : L ≠ []
  nodup : L.Nodup
  adj : ∀ y ∈ L, G.Adj x y
  head_uncolored : f.col x (L.head nonempty) = none
  step : ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ c : Fin k, f.col x L[i + 1] = some c ∧ f.freeAt L[i] c

/-- Inductive fan-shifting: if `L` is a fan at `x` and `β` is free at both `x` and the last
vertex of `L`, then we can strictly increase the number of colored edges. -/
lemma extend_of_fan_free (x : V) :
    ∀ (n : ℕ) (f : PartialColoring G k) (L : List V) (hL : f.IsFan x L), L.length = n + 1 →
      ∀ (β : Fin k), f.freeAt x β → f.freeAt (L.getLast hL.nonempty) β →
      ∃ f' : PartialColoring G k, f.coloredPairs.card < f'.coloredPairs.card := by
  intro n
  induction n with
  | zero =>
    intro f L hL hlen β hxβ hlastβ
    match L with
    | [] => exact absurd rfl hL.nonempty
    | [y₀] =>
      have hxy₀ : G.Adj x y₀ := hL.adj y₀ (by simp)
      have hnone : f.col x y₀ = none := hL.head_uncolored
      have hy₀β : f.freeAt y₀ β := by simpa using hlastβ
      let f' := f.setEdge x y₀ β hxy₀ (fun w _ => hxβ w) (fun w _ => hy₀β w)
      refine ⟨f', Finset.card_lt_card ⟨?_, ?_⟩⟩
      · intro ⟨u, v⟩ hp
        simp only [coloredPairs, Finset.mem_filter, Finset.mem_univ, true_and, f', setEdge] at hp ⊢
        split_ifs <;> simp [hp]
      · intro hsub
        have hmem : (x, y₀) ∈ f'.coloredPairs := by
          simp [coloredPairs, f', setEdge]
        have hmem' := hsub hmem
        simp [coloredPairs, hnone] at hmem'
    | _ :: _ :: _ => simp at hlen
  | succ n ih =>
    intro f L hL hlen β hxβ hlastβ
    let y_last := L.getLast hL.nonempty
    let L' := L.dropLast
    have hL'_len : L'.length = n + 1 := by simp [L', hlen]
    have hL'_ne : L' ≠ [] := by intro h; simp [h] at hL'_len
    have hL_eq : L = L' ++ [y_last] := (List.dropLast_append_getLast hL.nonempty).symm
    have hlast_eq : L[n + 1]'(by omega) = y_last := by
      simp [y_last, List.getLast_eq_getElem, hlen]
    have hprev_eq : L[n]'(by omega) = L'.getLast hL'_ne := by
      rw [List.getLast_eq_getElem]
      have h1 : L'[n]'(by omega) = L[n]'(by omega) := by
        simp [L', List.getElem_dropLast]
      simpa [hL'_len] using h1.symm
    obtain ⟨c, hc_col, hc_free⟩ := hL.step n (by omega)
    rw [hlast_eq] at hc_col
    rw [hprev_eq] at hc_free
    have hxy_last : G.Adj x y_last := hL.adj y_last (List.getLast_mem hL.nonempty)
    have hnotmem : y_last ∉ L' := by
      have hnd := hL.nodup
      rw [hL_eq, List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 y_last hm y_last (by simp) rfl
    have hx_notmem : x ∉ L := fun hm => G.loopless.irrefl x (hL.adj x hm)
    let f₁ := f.setEdge x y_last β hxy_last (fun w _ => hxβ w) (fun w _ => hlastβ w)
    have hcards : f₁.coloredPairs = f.coloredPairs := by
      ext ⟨u, v⟩
      simp only [coloredPairs, Finset.mem_filter, Finset.mem_univ, true_and, f₁, setEdge]
      split_ifs with h1
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hc_col]
        · rw [f.symm]; simp [hc_col]
      · rfl
    have hf₁_xc : f₁.freeAt x c := by
      intro w hw
      simp only [f₁, setEdge] at hw
      split_ifs at hw with h1
      · have hβc : β = c := Option.some.inj hw
        exact hxβ y_last (hβc ▸ hc_col)
      · have hwy : w = y_last := f.proper x w y_last c hw hc_col
        exact h1 (by simp [hwy])
    have hcol_unchanged_of_mem : ∀ y ∈ L', ∀ w, f₁.col y w = f.col y w := by
      intro y hy w
      have hyx : y ≠ x := fun h => hx_notmem (h ▸ List.mem_of_mem_dropLast hy)
      have hyl : y ≠ y_last := fun h => hnotmem (h ▸ hy)
      simp [f₁, setEdge, hyx, hyl]
    have hcol_x_unchanged : ∀ y ∈ L', f₁.col x y = f.col x y := by
      intro y hy
      have hyl : y ≠ y_last := fun h => hnotmem (h ▸ hy)
      have hxy_ne : x ≠ y_last := G.ne_of_adj hxy_last
      simp [f₁, setEdge, hyl, hxy_ne]
    have hf₁_prevc : f₁.freeAt (L'.getLast hL'_ne) c := by
      intro w
      rw [hcol_unchanged_of_mem _ (List.getLast_mem hL'_ne) w]
      exact hc_free w
    have hL'_fan : f₁.IsFan x L' :=
      { nonempty := hL'_ne
        nodup := by
          have hnd := hL.nodup
          rw [hL_eq, List.nodup_append] at hnd
          exact hnd.1
        adj := fun y hy => hL.adj y (List.mem_of_mem_dropLast hy)
        head_uncolored := by
          have hhd : L'.head hL'_ne = L.head hL.nonempty := by
            simp only [List.head_eq_getElem_zero, L', List.getElem_dropLast]
          rw [hcol_x_unchanged _ (List.head_mem hL'_ne), hhd]
          exact hL.head_uncolored
        step := fun i hi => by
          have hiL : i + 1 < L.length := by omega
          obtain ⟨ci, hci_col, hci_free⟩ := hL.step i hiL
          have h1 : L'[i + 1] = L[i + 1] := List.getElem_dropLast hi
          have hi_lt' : i < L'.length := by omega
          have h2 : L'[i]'hi_lt' = L[i] := List.getElem_dropLast hi_lt'
          refine ⟨ci, ?_, ?_⟩
          · rw [hcol_x_unchanged _ (List.getElem_mem hi), h1]
            exact hci_col
          · intro w
            rw [hcol_unchanged_of_mem _ (List.getElem_mem (by omega)) w, h2]
            exact hci_free w }
    obtain ⟨f', hlt⟩ := ih f₁ L' hL'_fan hL'_len c hf₁_xc hf₁_prevc
    rw [hcards] at hlt
    exact ⟨f', hlt⟩

/-- Every Vizing fan extends to a maximal Vizing fan. -/
lemma exists_maximal_fan (f : PartialColoring G k) (x : V) (L₀ : List V) (hL₀ : f.IsFan x L₀) :
    ∃ L : List V, ∃ hL : f.IsFan x L,
      ∀ z : V, ∀ c : Fin k, f.col x z = some c → f.freeAt (L.getLast hL.nonempty) c → z ∈ L := by
  have haux : ∀ d : ℕ, ∀ L : List V, ∀ hL : f.IsFan x L,
      Fintype.card V - L.length = d →
      ∃ L' : List V, ∃ hL' : f.IsFan x L',
        ∀ z : V, ∀ c : Fin k, f.col x z = some c → f.freeAt (L'.getLast hL'.nonempty) c → z ∈ L' := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro L hL hd
      by_cases hmax : ∀ z : V, ∀ c : Fin k,
          f.col x z = some c → f.freeAt (L.getLast hL.nonempty) c → z ∈ L
      · exact ⟨L, hL, hmax⟩
      · push Not at hmax
        obtain ⟨z, c, hxz, hfree, hz_notmem⟩ := hmax
        have hlen_lt : L.length < Fintype.card V := by
          have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL.nodup
          have hlt' : L.toFinset.card < (Finset.univ : Finset V).card :=
            Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub =>
              hz_notmem (List.mem_toFinset.mp (hsub (Finset.mem_univ z)))⟩
          rw [hcard, Finset.card_univ] at hlt'
          exact hlt'
        let L1 := L ++ [z]
        have hL1 : f.IsFan x L1 :=
          { nonempty := by simp [L1]
            nodup := List.nodup_append.mpr ⟨hL.nodup, List.nodup_singleton z,
              fun a ha b hb hab => hz_notmem (by rw [← List.mem_singleton.mp hb, ← hab]; exact ha)⟩
            adj := fun y hy => by
              simp only [L1, List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | rfl
              · exact hL.adj y hy
              · exact f.of_some x y c hxz
            head_uncolored := by
              have hhd : L1.head (by simp [L1]) = L.head hL.nonempty := by
                cases L with
                | nil => exact absurd rfl hL.nonempty
                | cons a t => rfl
              rw [hhd]
              exact hL.head_uncolored
            step := fun i hi => by
              have hlen1 : L1.length = L.length + 1 := by simp [L1]
              by_cases hi' : i + 1 < L.length
              · obtain ⟨ci, hcol, hfr⟩ := hL.step i hi'
                refine ⟨ci, ?_, ?_⟩
                · simpa [L1, List.getElem_append_left hi'] using hcol
                · simpa [L1, List.getElem_append_left (show i < L.length by omega)] using hfr
              · have hi_eq : i + 1 = L.length := by omega
                refine ⟨c, ?_, ?_⟩
                · have : L1[i + 1] = z := by
                    simp [L1, hi_eq]
                  rw [this]
                  exact hxz
                · have : L1[i] = L.getLast hL.nonempty := by
                    rw [List.getLast_eq_getElem]
                    have hltL : i < L.length := by omega
                    rw [List.getElem_append_left hltL]
                    congr 1; omega
                  rw [this]
                  exact hfree }
        have hd1 : Fintype.card V - L1.length < d := by
          have : L1.length = L.length + 1 := by simp [L1]
          omega
        exact ih (Fintype.card V - L1.length) hd1 L1 hL1 rfl
  exact haux (Fintype.card V - L₀.length) L₀ hL₀ rfl

/-- Core Vizing extension step: any uncolored edge can be added (possibly recoloring existing
edges) with `G.maxDegree + 1` colors. -/
lemma extend_one_edge [DecidableRel G.Adj] (f : PartialColoring G (G.maxDegree + 1))
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hnone : f.col x y₀ = none) :
    ∃ f' : PartialColoring G (G.maxDegree + 1), f.coloredPairs.card < f'.coloredPairs.card := by
  classical
  have hfan0 : f.IsFan x [y₀] :=
    { nonempty := List.cons_ne_nil _ _
      nodup := List.nodup_singleton y₀
      adj := fun y hy => by rw [List.mem_singleton.mp hy]; exact hxy₀
      head_uncolored := hnone
      step := fun i hi => by simp at hi }
  obtain ⟨L, hL, hmax⟩ := exists_maximal_fan f x [y₀] hfan0
  set y_m := L.getLast hL.nonempty
  obtain ⟨α, hαx⟩ := f.exists_free_color x
  obtain ⟨β, hβm⟩ := f.exists_free_color y_m
  by_cases hβx : f.freeAt x β
  · exact extend_of_fan_free x (L.length - 1) f L hL
      (Nat.sub_add_cancel (List.length_pos_iff.mpr hL.nonempty)).symm β hβx hβm
  · -- β is used at x on some edge (x, z); by maximality z ∈ L.
    have hβx' : ∃ z, f.col x z = some β := by
      unfold freeAt at hβx; push Not at hβx; exact hβx
    obtain ⟨z, hxz⟩ := hβx'
    have hαβ : α ≠ β := fun h => hαx z (h ▸ hxz)
    have hz_mem : z ∈ L := hmax z β hxz hβm
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hz_mem
    have hidx_pos : 0 < idx := by
      by_contra h0
      have hidx0 : idx = 0 := by omega
      have hz_hd : z = L.head hL.nonempty := by
        subst hidx0
        rw [← hidx_eq, List.head_eq_getElem_zero]
      rw [hz_hd, hL.head_uncolored] at hxz
      cases hxz
    set r := idx - 1
    have hr1 : r + 1 = idx := by omega
    have hr_lt : r + 1 < L.length := by omega
    set y_r := L[r]'(by omega)
    have hβr : f.freeAt y_r β := by
      obtain ⟨c, hcol, hfr⟩ := hL.step r hr_lt
      have : L[r + 1]'hr_lt = z := by simp only [hr1]; exact hidx_eq
      rw [this, hxz] at hcol
      have hcβ : c = β := Option.some.inj hcol.symm
      exact hcβ ▸ hfr
    have hyr_ne_ym : y_r ≠ y_m := by
      intro heq
      have hlast : L[L.length - 1]'(by omega) = y_m := (List.getLast_eq_getElem hL.nonempty).symm
      have hidx_same := (List.Nodup.getElem_inj_iff hL.nodup).mp (heq.trans hlast.symm)
      omega
    have hyr_ne_x : y_r ≠ x := (G.ne_of_adj (hL.adj y_r (List.getElem_mem (by omega)))).symm
    have hym_ne_x : y_m ≠ x := (G.ne_of_adj (hL.adj y_m (List.getLast_mem hL.nonempty))).symm
    let H := f.kempeGraph α β
    have hdegH : ∀ v, H.degree v ≤ 2 := fun v => f.kempeGraph_degree_le_two α β v
    have hdegx : H.degree x ≤ 1 := f.kempeGraph_degree_le_one_of_free_left α β hαx
    have hdegr : H.degree y_r ≤ 1 := f.kempeGraph_degree_le_one_of_free_right α β hβr
    have hdegm : H.degree y_m ≤ 1 := f.kempeGraph_degree_le_one_of_free_right α β hβm
    have hnot_both : ¬ H.Reachable x y_r ∨ ¬ H.Reachable x y_m := by
      by_contra hboth
      push Not at hboth
      exact hyr_ne_ym (kempe_at_most_one_other_endpoint H hdegH hdegx
        hyr_ne_x hym_ne_x hboth.1 hboth.2 hdegr hdegm)
    let f₁ := f.kempeSwap x α β
    have hcards : f₁.coloredPairs = f.coloredPairs := f.kempeSwap_coloredPairs x α β
    have hf₁_xβ : f₁.freeAt x β :=
      f.kempeSwap_freeAt_of_reachable_left x α β hαβ SimpleGraph.Reachable.rfl hαx
    have hstep_other : ∀ (i : ℕ) (hi : i + 1 < L.length), i ≠ r →
        ∃ c : Fin (G.maxDegree + 1), f₁.col x L[i + 1] = some c ∧ f₁.freeAt L[i] c := by
      intro i hi hir
      obtain ⟨ci, hci_col, hci_free⟩ := hL.step i hi
      have hci_ne_α : ci ≠ α := fun h => hαx L[i + 1] (h ▸ hci_col)
      have hci_ne_β : ci ≠ β := by
        intro h
        have hsame : L[i + 1] = z := f.proper x L[i + 1] z β (h ▸ hci_col) hxz
        have hidx_same := (List.Nodup.getElem_inj_iff hL.nodup).mp (hsame.trans hidx_eq.symm)
        omega
      refine ⟨ci, (f.kempeSwap_col_of_ne x α β hci_ne_α hci_ne_β).mpr hci_col, ?_⟩
      intro w hw
      exact hci_free w ((f.kempeSwap_col_of_ne x α β hci_ne_α hci_ne_β).mp hw)
    rcases hnot_both with hnr | hnm
    · -- Case 2a: y_r is NOT in x's (α, β)-component; use prefix L' = L.take (r + 1).
      let L' := L.take (r + 1)
      have hL'_len : L'.length = r + 1 := List.length_take_of_le (by omega)
      have hL'_ne : L' ≠ [] := by intro h; simp [h] at hL'_len
      have hL'_last : L'.getLast hL'_ne = y_r := by
        rw [List.getLast_eq_getElem]
        simp [L', y_r, hL'_len]
      have hf₁_yrβ : f₁.freeAt y_r β := by
        intro w
        rw [f.kempeSwap_col_of_not_reachable x α β hnr w]
        exact hβr w
      have hL'_fan : f₁.IsFan x L' :=
        { nonempty := hL'_ne
          nodup := hL.nodup.take
          adj := fun y hy => hL.adj y (List.mem_of_mem_take hy)
          head_uncolored := by
            have hhd : L'.head hL'_ne = L.head hL.nonempty := by
              cases L with
              | nil => exact absurd rfl hL.nonempty
              | cons a t => rfl
            rw [hhd]
            simp [f₁, kempeSwap, hL.head_uncolored, swapOpt]
          step := fun i hi => by
            have hi' : i + 1 < r + 1 := by omega
            have hiL : i + 1 < L.length := by omega
            obtain ⟨ci, hcol, hfr⟩ := hstep_other i hiL (by omega)
            refine ⟨ci, ?_, ?_⟩
            · simpa [L', List.getElem_take] using hcol
            · simpa [L', List.getElem_take] using hfr }
      obtain ⟨f', hlt⟩ := extend_of_fan_free x r f₁ L' hL'_fan hL'_len β hf₁_xβ
        (hL'_last.symm ▸ hf₁_yrβ)
      rw [hcards] at hlt
      exact ⟨f', hlt⟩
    · -- Case 2b: y_m is NOT in x's (α, β)-component.
      by_cases hrr : H.Reachable x y_r
      · -- y_r IS in x's (α, β)-component: full fan L stays a valid fan in f₁!
        have hf₁_ymβ : f₁.freeAt y_m β := by
          intro w
          rw [f.kempeSwap_col_of_not_reachable x α β hnm w]
          exact hβm w
        have hL_fan₁ : f₁.IsFan x L :=
          { nonempty := hL.nonempty
            nodup := hL.nodup
            adj := hL.adj
            head_uncolored := by simp [f₁, kempeSwap, hL.head_uncolored, swapOpt]
            step := fun i hi => by
              by_cases hir : i = r
              · subst hir
                refine ⟨α, ?_, ?_⟩
                · have h1 : L[r + 1] = z := by simp only [hr1]; exact hidx_eq
                  rw [h1]
                  simp [f₁, kempeSwap, SimpleGraph.Reachable.rfl, hxz, swapOpt, hαβ.symm]
                · exact f.kempeSwap_freeAt_of_reachable_right x α β hrr hβr
              · exact hstep_other i hi hir }
        obtain ⟨f', hlt⟩ := extend_of_fan_free x (L.length - 1) f₁ L hL_fan₁
          (Nat.sub_add_cancel (List.length_pos_iff.mpr hL.nonempty)).symm β hf₁_xβ hf₁_ymβ
        rw [hcards] at hlt
        exact ⟨f', hlt⟩
      · -- Even y_r is not reachable: same prefix argument as Case 2a!
        let L' := L.take (r + 1)
        have hL'_len : L'.length = r + 1 := List.length_take_of_le (by omega)
        have hL'_ne : L' ≠ [] := by intro h; simp [h] at hL'_len
        have hL'_last : L'.getLast hL'_ne = y_r := by
          rw [List.getLast_eq_getElem]
          simp [L', y_r, hL'_len]
        have hf₁_yrβ : f₁.freeAt y_r β := by
          intro w
          rw [f.kempeSwap_col_of_not_reachable x α β hrr w]
          exact hβr w
        have hL'_fan : f₁.IsFan x L' :=
          { nonempty := hL'_ne
            nodup := hL.nodup.take
            adj := fun y hy => hL.adj y (List.mem_of_mem_take hy)
            head_uncolored := by
              have hhd : L'.head hL'_ne = L.head hL.nonempty := by
                cases L with
                | nil => exact absurd rfl hL.nonempty
                | cons a t => rfl
              rw [hhd]
              simp [f₁, kempeSwap, hL.head_uncolored, swapOpt]
            step := fun i hi => by
              have hi' : i + 1 < r + 1 := by omega
              have hiL : i + 1 < L.length := by omega
              obtain ⟨ci, hcol, hfr⟩ := hstep_other i hiL (by omega)
              refine ⟨ci, ?_, ?_⟩
              · simpa [L', List.getElem_take] using hcol
              · simpa [L', List.getElem_take] using hfr }
        obtain ⟨f', hlt⟩ := extend_of_fan_free x r f₁ L' hL'_fan hL'_len β hf₁_xβ
          (hL'_last.symm ▸ hf₁_yrβ)
        rw [hcards] at hlt
        exact ⟨f', hlt⟩

/-- Existence of a complete proper edge coloring with `G.maxDegree + 1` colors. -/
lemma exists_total_coloring [DecidableRel G.Adj] :
    ∃ f : PartialColoring G (G.maxDegree + 1), ∀ u v, G.Adj u v → (f.col u v).isSome := by
  have haux : ∀ d : ℕ, ∀ f : PartialColoring G (G.maxDegree + 1),
      Fintype.card (V × V) - f.coloredPairs.card = d →
      ∃ f' : PartialColoring G (G.maxDegree + 1), ∀ u v, G.Adj u v → (f'.col u v).isSome := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hd
      by_cases htot : ∀ u v, G.Adj u v → (f.col u v).isSome
      · exact ⟨f, htot⟩
      · push Not at htot
        obtain ⟨x, y₀, hxy₀, hnone⟩ := htot
        have hnone' : f.col x y₀ = none := Option.not_isSome_iff_eq_none.mp hnone
        obtain ⟨f', hlt⟩ := f.extend_one_edge hxy₀ hnone'
        have hle : f'.coloredPairs.card ≤ Fintype.card (V × V) :=
          Finset.card_le_univ f'.coloredPairs
        exact ih (Fintype.card (V × V) - f'.coloredPairs.card) (by omega) f' rfl
  exact haux _ (PartialColoring.empty G (G.maxDegree + 1)) rfl

end PartialColoring

/-! ### 4. Main theorem -/

/-- Upper bound: every finite simple graph is `(G.maxDegree + 1)`-edge-colorable. -/
lemma edgeColorable_maxDegree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.EdgeColorable (G.maxDegree + 1) := by
  obtain ⟨f, htot⟩ := PartialColoring.exists_total_coloring (G := G)
  let liftCol : Sym2 V → Option (Fin (G.maxDegree + 1)) := Sym2.lift ⟨f.col, f.symm⟩
  have hlift_some : ∀ e : G.edgeSet, (liftCol e.val).isSome := by
    intro ⟨e, he⟩
    refine Sym2.ind (fun u v huv => ?_) e he
    exact htot u v (G.mem_edgeSet.mp huv)
  let c : G.EdgeLabeling (Fin (G.maxDegree + 1)) := fun e => (liftCol e.val).get (hlift_some e)
  refine ⟨c, fun e₁ e₂ hne hadj hcol => ?_⟩
  obtain ⟨v, hv₁, hv₂⟩ := hadj
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv₂
  have hsome₁ : liftCol e₁.val = some (c e₁) := (Option.some_get (hlift_some e₁)).symm
  have hsome₂ : liftCol e₂.val = some (c e₂) := (Option.some_get (hlift_some e₂)).symm
  rw [hu] at hsome₁
  rw [hw] at hsome₂
  have hfu : f.col v u = some (c e₁) := hsome₁
  have hfw : f.col v w = some (c e₂) := hsome₂
  rw [hcol] at hfu
  have huw : u = w := f.proper v u w (c e₂) hfu hfw
  apply hne
  apply Subtype.ext
  rw [hu, hw, huw]

/-- **Vizing's theorem (1964):** $\Delta(G) \le \chi'(G) \le \Delta(G) + 1$. -/
theorem vizing_theorem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.chromaticIndex ∧ G.chromaticIndex ≤ G.maxDegree + 1 :=
  ⟨maxDegree_le_chromaticIndex G, Nat.sInf_le (edgeColorable_maxDegree_add_one G)⟩

end VizingTheorem
