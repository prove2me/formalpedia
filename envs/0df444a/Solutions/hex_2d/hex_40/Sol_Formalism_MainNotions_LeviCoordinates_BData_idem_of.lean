-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.idem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:44:22.465845+00:00
-- url     : https://prove2.me/submissions/418e68b1-5e39-4862-8f57-889fbead204a

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_94.hex_d0.Thm_Formalism_MainNotions_LeviCoordinates_BData_meas_orbit
import Theorems.hex_7e.hex_a9.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData_meas___89d0edcdfde8
import Theorems.hex_62.hex_17.Thm_Formalism_MainNotions_LeviCoordinates_BData_integrable_F
import Theorems.hex_5f.hex_65.Thm_Formalism_MainNotions_LeviCoordinates_BData_integral_F
import Theorems.hex_ff.hex_91.Thm_Formalism_MainNotions_LeviCoordinates_BData_integral_normF
import Theorems.hex_22.hex_45.Thm_Formalism_MainNotions_LeviCoordinates_BData_idempotent_convolution_self
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5d.hex_d5.Thm_Formalism_MainNotions_LeviCoordinates_BData_ae_mem
import Theorems.hex_82.hex_a9.Thm_Formalism_MainNotions_LeviCoordinates_BData_integrable_conv
import Theorems.hex_b0.hex_63.Thm_Formalism_MainNotions_LeviCoordinates_unitary_group_mul_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} (he : X.ConvolutionKernelIntegrable) (hf : X.EFix) : X.IdemStep B := by
  intro χ hχ x hx
  have : SigmaFinite X.μG := hX.2.2.2.2.1.1
  obtain ⟨M, hM⟩ := hχ.2.2.2.1
  set f : Formalism.QuantumDeterminants.Mt X.k X.r → Formalism.QuantumDeterminants.Mt X.k X.r → X.Vp := fun g y =>
    (X.e (Matrix.of g) * X.E2 (Matrix.of g) (Matrix.of y)) • X.Φ B χ (x * Matrix.of y) with hfdef

  have hmeas : AEStronglyMeasurable (Function.uncurry f) (X.μG.prod X.μG) := by
    have m1 : AEStronglyMeasurable (fun p : Formalism.QuantumDeterminants.Mt X.k X.r × Formalism.QuantumDeterminants.Mt X.k X.r => X.e (Matrix.of p.1))
        (X.μG.prod X.μG) := he.aestronglyMeasurable.comp_fst
    have m2 : AEStronglyMeasurable (fun p : Formalism.QuantumDeterminants.Mt X.k X.r × Formalism.QuantumDeterminants.Mt X.k X.r =>
        X.E2 (Matrix.of p.1) (Matrix.of p.2)) (X.μG.prod X.μG) := by
      unfold E2
      refine AEStronglyMeasurable.const_mul ?_ _
      exact Complex.continuous_conj.comp_aestronglyMeasurable
        ((meas_orbit hX X.w).comp_fst.inner (meas_orbit hX X.w).comp_snd)
    have m3 : AEStronglyMeasurable (fun p : Formalism.QuantumDeterminants.Mt X.k X.r × Formalism.QuantumDeterminants.Mt X.k X.r =>
        X.Φ B χ (x * Matrix.of p.2)) (X.μG.prod X.μG) := (meas_Φ hX hχ hx).comp_snd
    exact (m1.mul m2).smul m3
  have hbound : ∀ g : Mat X.k X.r, g ∈ X.G →
      ∫ y, ‖X.E2 g (Matrix.of y) • X.Φ B χ (x * Matrix.of y)‖ ∂X.μG ≤ M * ∫ y, ‖X.e (Matrix.of y)‖ ∂X.μG := by
    intro g hg
    rw [integral_normF hX hχ hx hg, ← integral_const_mul]
    refine integral_mono_ae (integrable_conv hX hχ he (unitary_group_mul_mem hx hg)).norm (he.norm.const_mul M) ?_
    filter_upwards [ae_mem hX] with y hy
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (unitary_group_mul_mem (unitary_group_mul_mem hx hg) hy)) (norm_nonneg _)
  have hint : Integrable (Function.uncurry f) (X.μG.prod X.μG) := by
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [ae_mem hX] with g hg
      have := (integrable_F hX hχ he hx hg).smul (X.e (Matrix.of g))
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [Function.uncurry, hfdef, Pi.smul_apply, smul_smul]
    · refine Integrable.mono' (he.norm.mul_const (M * ∫ y, ‖X.e (Matrix.of y)‖ ∂X.μG))
        hmeas.norm.integral_prod_right' ?_
      filter_upwards [ae_mem hX] with g hg
      have e1 : ∀ y, ‖Function.uncurry f (g, y)‖ =
          ‖X.e (Matrix.of g)‖ * ‖X.E2 (Matrix.of g) (Matrix.of y) • X.Φ B χ (x * Matrix.of y)‖ := by
        intro y
        simp only [Function.uncurry, hfdef, mul_smul, norm_smul]
      simp only [e1]
      rw [integral_const_mul, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (norm_nonneg _) (integral_nonneg fun y => norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hbound _ hg) (norm_nonneg _)

  have s1 : rconv X.μG X.e (X.Wf B χ) x = ∫ g, ∫ y, f g y ∂X.μG ∂X.μG := by
    unfold rconv
    refine integral_congr_ae ?_
    filter_upwards [ae_mem hX] with g hg
    have : X.Wf B χ (x * Matrix.of g) = ∫ y, X.E2 (Matrix.of g) (Matrix.of y) • X.Φ B χ (x * Matrix.of y) ∂X.μG := by
      rw [integral_F hX hχ hx hg]
      rfl
    rw [this, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hfdef, mul_smul]
  rw [s1, integral_integral_swap hint]
  unfold Wf rconv
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hfdef]
  rw [integral_smul_const, idempotent_convolution_self hf]
end Formalism.MainNotions.LeviCoordinates.BData
