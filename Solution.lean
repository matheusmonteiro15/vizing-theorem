module

public import VizingTheorem

/-!
# Proved Solution for Vizing's Theorem

Connects `OverfullConjecture.overfull_conjecture.variants.vizing` from `Challenge.lean`
to the complete sorry-free proof in `VizingTheorem.Proof`.
-/

@[expose] public section

open SimpleGraph Finset

namespace OverfullConjecture

/--
**Vizing's theorem (1964).**

Every finite simple graph satisfies $\Delta(G) \le \chi'(G) \le \Delta(G) + 1$.
-/
theorem overfull_conjecture.variants.vizing
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.chromaticIndex ∧ G.chromaticIndex ≤ G.maxDegree + 1 :=
  VizingTheorem.vizing_theorem G

end OverfullConjecture
