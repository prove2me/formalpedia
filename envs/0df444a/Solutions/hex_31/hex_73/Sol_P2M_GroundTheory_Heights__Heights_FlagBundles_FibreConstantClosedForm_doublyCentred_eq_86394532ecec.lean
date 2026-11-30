-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_doublyCentred_eq_86394532ecec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:29.557151+00:00
-- url     : https://prove2.me/submissions/14a6e2eb-7389-48ac-a46f-bb5d36f0b575

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_e6.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_eval_two_f84f798d189e
import Theorems.hex_75.hex_85.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_X_pow_b89d839deb5f
import Theorems.hex_63.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_isum_efb450b387f7
import Theorems.hex_09.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_snd_6dbcd5f79e4b
import Theorems.hex_56.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_fst_88c3d471033e
import Theorems.hex_ea.hex_24.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_squareMean_eq_4e7207461a9c
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
theorem _root_.solution (g : MvPolynomial (Fin 2) ℝ) (c : ℝ) :
    doublyCentred g c = ∑ d ∈ g.support, g.coeff d *
      (centredPrimitive (Polynomial.X ^ d 0) c * centredPrimitive (Polynomial.X ^ d 1) c) := by
  have hpt : ∀ s t : ℝ, eval ![s, t] g - (1 / 2) * (∫ x in (-1 : ℝ)..1, eval ![x, t] g) -
      (1 / 2) * (∫ y in (-1 : ℝ)..1, eval ![s, y] g) + squareMean g =
      ∑ d ∈ g.support, g.coeff d * ((s ^ d 0 - uniformMean (fun t : ℝ => t ^ d 0)) *
        (t ^ d 1 - uniformMean (fun t : ℝ => t ^ d 1))) := by
    intro s t
    rw [eval_two, integral_fst, integral_snd, squareMean_eq]
    simp only [uniformMean, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hin : ∀ s : ℝ, ∫ t in (-1 : ℝ)..c, ∑ d ∈ g.support, g.coeff d *
      ((s ^ d 0 - uniformMean (fun t : ℝ => t ^ d 0)) *
        (t ^ d 1 - uniformMean (fun t : ℝ => t ^ d 1))) =
      ∑ d ∈ g.support, g.coeff d * (s ^ d 0 - uniformMean (fun t : ℝ => t ^ d 0)) *
        centredPrimitive (Polynomial.X ^ d 1) c := by
    intro s
    rw [isum _ _ _ _ (fun d _ => by fun_prop)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [centredPrimitive_X_pow, ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  unfold doublyCentred
  simp_rw [hpt, hin]
  rw [isum _ _ _ _ (fun d _ => by fun_prop)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    centredPrimitive_X_pow (d 0)]
  ring
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
