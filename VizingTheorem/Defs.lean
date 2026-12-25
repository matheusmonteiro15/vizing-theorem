module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions for Vizing's Theorem

Verbatim definitions matching `Challenge.lean`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Two edges are **adjacent** if they share a vertex. -/
def EdgesAdjacent (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

/-- An edge labelling is a **proper edge colouring** if distinct adjacent edges receive
different colours. -/
def IsProperEdgeColoring {α : Type*} (c : G.EdgeLabeling α) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → EdgesAdjacent e.val f.val → c e ≠ c f

/-- `G` is **`n`-edge-colourable** if it has a proper edge colouring with `n` colours. -/
def EdgeColorable (n : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin n), G.IsProperEdgeColoring c

/-- The **chromatic index** `χ'(G)`: the least number of colours in a proper edge colouring. -/
noncomputable def chromaticIndex : ℕ :=
  sInf {n | G.EdgeColorable n}

end SimpleGraph
