-- Prove2me | Definitions.hex_95.hex_6a.Def_DiscreteConvex_LConvexFunctionsC_ThresholdSet
-- name    : DiscreteConvex_LConvexFunctionsC_ThresholdSet
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-28T00:34:11.670351+00:00
-- url     : https://prove2.me/theorems/956a41ad-8ce6-4977-bdad-3b604d26c9e2
-- title:
--   ThresholdSet
-- statement:
--   The $i$-th threshold set $U_i=\{v\in V:p(v)\ge\hat p_i\}$ (1-indexed, Eq. (4.4)).
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.103, Eq. (4.4).)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.103, Eq. (4.4)

import Mathlib
import Definitions.hex_a1.hex_f1.Def_DiscreteConvex_LConvexFunctionsC_SortedValues

namespace DiscreteConvex.LConvexFunctionsC

open Classical
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The `i`-th threshold set `Uᵢ = {v ∈ V : p(v) ≥ p̂ᵢ}` (1-indexed, Eq. (4.4)). -/
noncomputable def ThresholdSet (p : V → ℝ) (i : ℕ) : Finset V :=
  Finset.univ.filter (fun v => (SortedValues p).getD (i - 1) 0 ≤ p v)

end DiscreteConvex.LConvexFunctionsC


