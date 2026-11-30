-- Prove2me | solution 1 for O3.belowRegularizer_le_radius_budget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:06.062747+00:00
-- url     : https://prove2.me/submissions/ca0c573a-0d7c-4a5e-860a-3167847f8a1b

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {p sigma D R : ℝ}
    (hsigma : 0 < sigma) (hR : 0 ≤ R) (hDR : R ≤ D)
    {x0 x : Point d} (hxR : lpNorm p (x - x0) ≤ R) :
    (1 / sigma) * quadraticRegularizer p x0 x ≤ D ^ 2 / (2 * sigma) := by
  have hx0 : 0 ≤ lpNorm p (x - x0) := lpNorm_nonneg _ _
  have hD : 0 ≤ D := hR.trans hDR
  unfold quadraticRegularizer
  have hsquare : (lpNorm p (x - x0)) ^ (2 : ℕ) ≤ D ^ 2 := by
    nlinarith
  have hsigma_ne : sigma ≠ 0 := hsigma.ne'
  field_simp [hsigma_ne]
  nlinarith
end O3
