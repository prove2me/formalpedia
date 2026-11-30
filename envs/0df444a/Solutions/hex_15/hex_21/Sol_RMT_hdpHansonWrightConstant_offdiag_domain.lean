-- Prove2me | solution 1 for RMT.hdpHansonWrightConstant_offdiag_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:29:32.882661+00:00
-- url     : https://prove2.me/submissions/381c6743-1ac6-4ef7-8634-e8cf3e426c20

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution :
    16 * exp 1 ≤ hdpHansonWrightConstant ^ 2 := by
  have hC_pos : 0 < hdpHansonWrightConstant := hdpHansonWrightConstant_pos
  have hexp_ge_one : 1 ≤ exp 1 := one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hC_ge_sixteen : 16 * exp 1 ≤ hdpHansonWrightConstant := by
    unfold hdpHansonWrightConstant
    have hmul := mul_le_mul_of_nonneg_left hexp_ge_one
      (by positivity : 0 ≤ 16 * exp 1)
    nlinarith
  have hC_ge_one : 1 ≤ hdpHansonWrightConstant := by
    unfold hdpHansonWrightConstant
    nlinarith [hexp_ge_one, sq_nonneg (exp 1)]
  have hC_sq_ge : hdpHansonWrightConstant ≤ hdpHansonWrightConstant ^ 2 := by
    have hmul := mul_le_mul hC_ge_one (le_refl hdpHansonWrightConstant)
      hC_pos.le hC_pos.le
    simpa [pow_two] using hmul
  exact hC_ge_sixteen.trans hC_sq_ge
end RMT
