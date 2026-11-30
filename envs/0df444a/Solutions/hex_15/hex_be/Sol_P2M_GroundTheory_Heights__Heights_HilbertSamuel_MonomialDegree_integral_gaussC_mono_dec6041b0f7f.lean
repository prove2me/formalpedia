-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integral_gaussC_mono_dec6041b0f7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:46.916914+00:00
-- url     : https://prove2.me/submissions/e88ade8d-8ade-4efe-8319-fa325093cf5d

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_f0.hex_27.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sphMonom_continuous_f
import Theorems.hex_77.hex_94.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sphMonom_continuous_sqN
import Theorems.hex_d4.hex_dd.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sphMonom_f_smul
import Theorems.hex_5f.hex_3a.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sphMonom_integral_sphProb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
theorem _root_.solution (D n : ℕ) {a b : Fin (D + 1) → ℕ} (ha : ∑ i, a i = n) (hb : ∑ i, b i = n) :
    ∫ w, starRingEnd ℂ (monoC a w) * monoC b w * ((((Real.sqrt (sqN w)) ^ (2 * n))⁻¹ : ℝ) : ℂ)
        ∂(gaussC (D + 1)) =
      ∫ w, starRingEnd ℂ (monoC a w) * monoC b w ∂(sphProb (D + 1)) := by
  rw [sphMonom_integral_sphProb _ (sphMonom_continuous_f a b)]
  unfold gaussC
  simp only [ENNReal.ofReal]
  have hm : Measurable fun z : Fin (D + 1) → ℂ =>
      Real.toNNReal ((Real.pi ^ (D + 1))⁻¹ * Real.exp (-sqN z)) :=
    (measurable_const.mul (Real.measurable_exp.comp
      sphMonom_continuous_sqN.measurable.neg)).real_toNNReal
  rw [integral_withDensity_eq_integral_smul hm, ← integral_const_mul]
  congr 1
  funext z
  rw [sphMonom_f_smul, ha, hb, NNReal.smul_def, Real.coe_toNNReal _ (by positivity),
    Complex.real_smul]
  push_cast
  rw [inv_pow, two_mul]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
