-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.hasDerivAt_tau_gv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:33:27.590374+00:00
-- url     : https://prove2.me/submissions/933680d2-11b7-4345-ae95-0d36df277c68

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_d9.hex_6c.Thm_Formalism_IndefR_SchurOrthogonalityAlt_tau_expS_gv
import Theorems.hex_15.hex_1c.Thm_Formalism_IndefR_SchurOrthogonalityAlt_kerDeriv_continuous
import Theorems.hex_e8.hex_63.Thm_Formalism_IndefR_SchurOrthogonalityAlt_hasDerivAt_ker
import Theorems.hex_07.hex_01.Thm_Formalism_IndefR_SchurOrthogonalityAlt_kerBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_12.Thm_PI_KFinSmoothW_Gard_cont_orbit
import Theorems.hex_45.hex_6e.Thm_PI_KFinSmoothW_Gard_umat_closedEmb
import Theorems.hex_b1.hex_82.Thm_PI_KFinSmoothW_cont_orbit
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) (x : H) :
    HasDerivAt (fun t : ℝ => τ (NormedSpace.exp (t • Z)) (gv ε τ Φ x)) (gv ε τ (dKer Z Φ) x) 0 := by
  have hum : Continuous (umat : UJ ε → Matrix (Fin n) (Fin n) ℂ) := (Gard.umat_closedEmb ε).continuous
  obtain ⟨bnd, hbc, hbs, hle⟩ := kerBound (ε := ε) hΦ hΦc Z
  have hbi : Integrable (fun h => ‖x‖ * bnd h) (muG ε) := (hbc.integrable_of_hasCompactSupport hbs).const_mul _
  have e0 : NormedSpace.exp ((0 : ℝ) • -Z) = 1 := by simp
  have hFm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun h : UJ ε => Φ (NormedSpace.exp (t • -Z) * umat h) • τ (umat h) x) (muG ε) :=
    Eventually.of_forall fun t =>
      ((hΦ.continuous.comp ((PI.BesselDerivW.mulLc (NormedSpace.exp (t • -Z))).continuous.comp hum)).smul
        (Gard.cont_orbit hτ x)).aestronglyMeasurable
  have hFi : Integrable (fun h : UJ ε => Φ (NormedSpace.exp ((0 : ℝ) • -Z) * umat h) • τ (umat h) x)
      (muG ε) := by
    rw [e0]
    simp only [Matrix.one_mul]
    exact gvS_integrable hτ hΦ.continuous hΦc x
  have hF'm : AEStronglyMeasurable (fun h : UJ ε =>
      fderiv ℝ Φ (NormedSpace.exp ((0 : ℝ) • -Z) * umat h) (NormedSpace.exp ((0 : ℝ) • -Z) * -Z * umat h) •
        τ (umat h) x) (muG ε) :=
    ((kerDeriv_continuous hΦ Z continuous_const hum).smul (Gard.cont_orbit hτ x)).aestronglyMeasurable
  have hbd : ∀ᵐ h ∂(muG ε), ∀ t ∈ ball (0 : ℝ) 1,
      ‖fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h) •
        τ (umat h) x‖ ≤ ‖x‖ * bnd h := by
    refine Eventually.of_forall fun h t ht => ?_
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at ht
    rw [norm_smul, hτ.2.1 _ h.2 x, mul_comm]
    exact mul_le_mul_of_nonneg_left (hle h t ⟨ht.1.le, ht.2.le⟩) (norm_nonneg x)
  have hdiff : ∀ᵐ h ∂(muG ε), ∀ t ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Φ (NormedSpace.exp (u • -Z) * umat h) • τ (umat h) x)
        (fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h) •
          τ (umat h) x) t :=
    Eventually.of_forall fun h t _ => (hasDerivAt_ker hΦ Z (umat h) t).smul_const (τ (umat h) x)
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := muG ε)
    (F := fun (t : ℝ) (h : UJ ε) => Φ (NormedSpace.exp (t • -Z) * umat h) • τ (umat h) x)
    (F' := fun (t : ℝ) (h : UJ ε) =>
      fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h) • τ (umat h) x)
    (x₀ := 0) (bound := fun h => ‖x‖ * bnd h) (ball_mem_nhds (0 : ℝ) one_pos) hFm hFi hF'm hbd hbi hdiff).2
  have e1 : (fun t : ℝ => τ (NormedSpace.exp (t • Z)) (gv ε τ Φ x)) =
      fun t : ℝ => ∫ h, Φ (NormedSpace.exp (t • -Z) * umat h) • τ (umat h) x ∂(muG ε) :=
    funext fun t => tau_expS_gv hτ hΦ.continuous hΦc hZ t x
  have e2 : ∫ h, fderiv ℝ Φ (NormedSpace.exp ((0 : ℝ) • -Z) * umat h)
      (NormedSpace.exp ((0 : ℝ) • -Z) * -Z * umat h) • τ (umat h) x ∂(muG ε) = gv ε τ (dKer Z Φ) x := by
    rw [e0]
    simp only [Matrix.one_mul]
    rfl
  rw [e1, ← e2]
  exact hD
end Formalism.IndefR.SchurOrthogonalityAlt
