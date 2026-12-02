-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.norm_uc_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:01.564353+00:00
-- url     : https://prove2.me/submissions/6e28c8f2-cc8f-4c08-9fc9-ceefba29efc3

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_d3.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_rsmul_r
import Theorems.hex_04.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sum_r
import Theorems.hex_8e.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_inner_uc
import Theorems.hex_6e.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    ‖uc K v‖ ^ 2 = ∑ k, (z K k v).im ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_uc _ v _ (uc_mem _ v), uc, Hf_sum_r, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Hf_rsmul_r, Complex.im_ofReal_mul, z]; ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
