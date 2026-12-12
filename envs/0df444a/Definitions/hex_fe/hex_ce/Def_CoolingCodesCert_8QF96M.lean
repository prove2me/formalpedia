-- Prove2me | Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M
-- name    : CoolingCodesCert_8QF96M
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T23:40:57.233315+00:00
-- url     : https://prove2.me/theorems/feceff27-ea60-5651-b302-5eb93a2014ab
-- title:
--   Core Lean 4 Definitions for Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinemen
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes** (`ARR-2026-3Z52WEEHN48QF96M`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CoolingCodesCert.lean` ([AIRR.SCIENCE record `ARR-2026-3Z52WEEHN48QF96M`](https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean (definitions)

/-
Deep Constructive Lean 4.36.0 Formalization (0 sorry, 0 grind, 0 custom axioms)
Exact O(1) Closed-Form Evaluation of z_{w-1}(x), Dual Gap-Closing RBIBD Families
for (n, t, w, w-2)-CPECC Codes, and Even-t Residual-Degree Refinement
(strictly advancing Liu, Zhang, Yu, Zhang, and Ji, arXiv:2611.34386v1).
-/

namespace CoolingCodesOptimalBounds

/-- Distance from integer x to interval I_q = [q*(w-2), q*(w-1)]. -/
def intervalDist (w q x : Nat) : Nat :=
  if x < q * (w - 2) then q * (w - 2) - x
  else if q * (w - 1) < x then x - q * (w - 1)
  else 0

/-- Our exact O(1) closed-form formula for z_{w-1}(x) for ALL w >= 4 and ALL x >= 0! -/
def zClosedForm (w x : Nat) : Nat :=
  let p := x / (w - 1)
  min (x - p * (w - 1)) ((p + 1) * (w - 2) - x)

end CoolingCodesOptimalBounds


