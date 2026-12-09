-- Prove2me | Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
-- name    : ProportionalBipartiteCore_96180M
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T14:37:24.269737+00:00
-- url     : https://prove2.me/theorems/5c27c91a-44bd-5ff2-bd60-efd0ff435ff0
-- title:
--   Core Lean 4 Definitions for Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Comp
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ProportionalBipartiteCore.lean` ([AIRR.SCIENCE record `ARR-2026-4ZFPQVH4AF96180M`](https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean (definitions)

/-
  ProportionalBipartiteCore.lean
  Standalone Mathlib-free, strictly constructive Lean 4.36.0 formalization
  for Frontier F27 (ARR-2026-4ZFPQVH4AF96180M):

    "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper
     Bounds for the Proportional Choice Number of Complete Bipartite Graphs"

  Author: Lluis Eriksson (editor@airr.science)
  Zero external imports, zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool.
  Verified under `lean -DwarningAsError=true`.
-/

namespace ProportionalBipartite

/-! ### 1. Exact Proportional Floor/Ceiling Primitives -/

/-- Exact proportional lower bound `floor(eta / k)`. -/
def propLower (eta k : Nat) : Nat := eta / k

/-- Exact proportional upper bound `ceil(eta / k)`. -/
def propUpper (eta k : Nat) : Nat := (eta + k - 1) / k

/-! ### 2. Exact Equal-2-Valuation Pinch Construction & Impossibility (Theorem 1.1) -/

/-- Exact 2-adic pinch parameters for `a = 2^(r+1)*(2u+1)`, `b = 2^(r+1)*(2v+1)` with `u < v`. -/
structure PinchParams where
  r : Nat
  u : Nat
  v : Nat
  huv : u < v

namespace PinchParams

def pow2 (P : PinchParams) : Nat := 2 ^ (P.r + 1)
def a (P : PinchParams) : Nat := P.pow2 * (2 * P.u + 1)
def b (P : PinchParams) : Nat := P.pow2 * (2 * P.v + 1)
def k (P : PinchParams) : Nat := P.pow2 * (P.u + P.v + 1)
def q (P : PinchParams) : Nat := P.u + P.v + 1
def j0 (P : PinchParams) : Nat := P.u + 1
def p (P : PinchParams) : Nat := (P.pow2 - 1) * (2 * P.v + 1)

/-- Explicit concrete specialization: `K_{2, 6}` at `k = 4` (`r = 0, u = 0, v = 1`). -/
def K26Params : PinchParams := ⟨0, 0, 1, by omega⟩

/-- Explicit concrete specialization: `K_{6, 10}` at `k = 8` (`r = 0, u = 1, v = 2`). -/
def K610Params : PinchParams := ⟨0, 1, 2, by omega⟩

end PinchParams

/-! ### 3. Self-Contained `K_{a, a}` Lower Bound (`chi_pc(K_{a,a}) >= a + 1`) -/

/-! ### 4. Core Arithmetic Lemmas of Theorem 1.2 (`chi_pc(K_{2, 2k-3}) <= k`, `k >= 3`) -/

/-! ### 5. Exact Classification Arithmetic for `K_{2, m}` (Corollary 1.3) -/

end ProportionalBipartite


