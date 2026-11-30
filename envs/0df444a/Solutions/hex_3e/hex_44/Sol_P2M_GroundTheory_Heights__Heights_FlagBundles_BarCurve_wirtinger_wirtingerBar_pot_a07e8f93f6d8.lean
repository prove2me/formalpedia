-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtinger_wirtingerBar_pot_a07e8f93f6d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:53:08.779468+00:00
-- url     : https://prove2.me/submissions/3ce46909-014e-4e2a-8135-da9caf44f107

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
import Theorems.hex_0e.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_normSqSum_one_36fc5092a34b
import Theorems.hex_9e.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_inner_eventuallyEq_6cbd8e1f2ef6
import Theorems.hex_f8.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_inner_545459e93f77
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b7.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_dNormSqSum_single_9c77a9ef8248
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
namespace GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
theorem _root_.solution (z : Fin 1 → ℂ) (hz : normSqSum z < 1) :
    wirtinger (fun w => wirtingerBar
        (fun v : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ)) 0 w) 0 z =
      ((2⁻¹ * ((1 - normSqSum z) ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [wirtinger, (inner_eventuallyEq z hz).fderiv_eq, (hasFDerivAt_inner z hz).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
    neg_apply, dNormSqSum_single, Pi.single_eq_same, smul_eq_mul,
    Complex.real_smul]
  have h1 : (1 * conj (z 0)).re = (z 0).re := by simp
  have h2 : (Complex.I * conj (z 0)).re = (z 0).im := by simp
  rw [h1, h2]
  have hS : normSqSum z = (z 0).re ^ 2 + (z 0).im ^ 2 := by
    rw [normSqSum_one, Complex.sq_norm, Complex.normSq_apply]; ring
  have ht : (1 - normSqSum z) ≠ 0 := (sub_pos.mpr hz).ne'
  have hc : ((1 - normSqSum z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
  conv_lhs => rw [← Complex.re_add_im (z 0)]
  have hSc : ((normSqSum z : ℝ) : ℂ) = ((z 0).re : ℂ) ^ 2 + ((z 0).im : ℂ) ^ 2 := by
    rw [hS]; push_cast; ring
  push_cast at hc ⊢
  field_simp
  rw [hSc]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  push_cast
  linear_combination (((z 0).re : ℂ) ^ 2 - ((z 0).im : ℂ) ^ 2 - 1) * Complex.I_sq
end GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
