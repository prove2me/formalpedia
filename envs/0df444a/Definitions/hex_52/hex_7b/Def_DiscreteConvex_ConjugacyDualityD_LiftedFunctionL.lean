-- Prove2me | Definitions.hex_52.hex_7b.Def_DiscreteConvex_ConjugacyDualityD_LiftedFunctionL
-- name    : DiscreteConvex_ConjugacyDualityD_LiftedFunctionL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-28T01:56:00.009987+00:00
-- url     : https://prove2.me/theorems/527b4d08-40e8-411f-b6b4-fb8e2f4a87e3
-- title:
--   LiftedFunctionL
-- statement:
--   The lift of $g$ to $\tilde V$ (as `Option V`).
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.178, Eq. (7.2), redeclared.)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.178, Eq. (7.2), redeclared

import Mathlib

namespace DiscreteConvex.ConjugacyDualityD

open Classical
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The lift `g̃` of `g` to `Ṽ` (as `Option V`). -/
def LiftedFunctionL (g : (V → ℤ) → WithTop ℝ) : (Option V → ℤ) → WithTop ℝ :=
  fun x => g (fun v => x (some v) - x none)

end DiscreteConvex.ConjugacyDualityD


