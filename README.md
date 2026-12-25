# Vizing's Theorem (`OverfullConjecture.overfull_conjecture.variants.vizing`)

A complete, sorry-free Lean 4 (`v4.37.1`) formalization of **Vizing's theorem** (1964), matching verbatim the statement and definitions in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f1a3c195f344443d9086d175f44f3ae9a57587d2/FormalConjectures/Wikipedia/OverfullConjecture.lean#L61-L65):

> For every finite simple graph $G$, $\Delta(G) \le \chi'(G) \le \Delta(G) + 1$.

## Proof Structure

- `Challenge.lean`: verbatim definitions (`SimpleGraph.EdgesAdjacent`, `SimpleGraph.IsProperEdgeColoring`, `SimpleGraph.EdgeColorable`, `SimpleGraph.chromaticIndex`) and target theorem `OverfullConjecture.overfull_conjecture.variants.vizing`.
- `VizingTheorem/Defs.lean`: verbatim definitions matching `Challenge.lean`.
- `VizingTheorem/Proof.lean`:
  1. **Lower bound** (`maxDegree_le_chromaticIndex`): edges incident to a maximum-degree vertex are pairwise adjacent and receive distinct colors.
  2. **Kempe chains** (`kempe_at_most_one_other_endpoint`): in any simple graph of maximum degree $\le 2$ with $\deg(x) \le 1$, any two simple paths starting at $x$ agree on their common prefix, so at most one other vertex of degree $\le 1$ is reachable from $x$.
  3. **Vizing fan and inductive shifting** (`extend_of_fan_free`, `exists_maximal_fan`, `extend_one_edge`): a maximal Vizing fan at an uncolored edge $(x, y_0)$ either shifts immediately or splits via a Kempe $(lpha, eta)$-chain swap into a shiftable fan.
- `Solution.lean`: exports the proved `OverfullConjecture.overfull_conjecture.variants.vizing`.

## Verification

```bash
lake --wfail build VizingTheorem Solution
python3 scripts/check-lean-sources.py
lake comparator --config "$(cat comparator.json)" --inadvisably-no-sandbox --json
```

Packaged for submission to the [Palomar Registry](https://submit.palomar-registry.org/) (`schema_version: "0.4"`).
