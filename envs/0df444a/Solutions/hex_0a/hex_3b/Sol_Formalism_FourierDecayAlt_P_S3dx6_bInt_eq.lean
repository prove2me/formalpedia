-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3dx6.bInt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:47:14.442669+00:00
-- url     : https://prove2.me/submissions/44218253-40fb-4203-9b75-4c4ea8ffe494

import Definitions.hex_2c.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointOfIso
import Definitions.hex_fc.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
import Theorems.hex_db.hex_1f.Thm_Formalism_FourierDecayAlt_P_S3dx6_adjoint_pi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_9b.hex_06.Thm_PI_WBL_Cv_uh_inv
import Theorems.hex_d4.hex_f9.Thm_PI_WBL_Cv_uh_mul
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.FourierDecayAlt.P.S3dx6
theorem _root_.solution {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq]
    {z : Fin (2 * r + k + 1) → ℂ} (c : ℂ) {π : Mx k r → (Wq →L[ℂ] Wq)} (hrep : IsCRepOn (UWset k r z) π)
    (hun : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖)
    {σ : Mx k r → (H →L[ℂ] H)} (hU : PI.WBL.Cv.SigU σ) (w0 y : H) {t γ : Mx k r} (ht : t ∈ UH (Hpk k r))
    (hγ : γ ∈ UH (Hpk k r))
    {p : Mt k r × Mt k r} (hp1 : Matrix.of p.1 ∈ UWset k r z) (hp2 : Matrix.of p.2 ∈ Nset k r) :
    bInt z c π σ w0 y t γ p = ContinuousLinearMap.adjoint (aInt z c π σ w0 y (γ⁻¹ * t) p) := by
  obtain ⟨p1, p2⟩ := p
  simp only at hp1 hp2
  unfold bInt aInt
  have hh : Matrix.of p1 ∈ UH (Hpk k r) := hp1.1
  have hn : Matrix.of p2 ∈ UH (Hpk k r) := hp2.1
  obtain ⟨-, hh2, hhi⟩ := PI.WBL.Cv.uh_inv hh
  obtain ⟨-, hn2, hni⟩ := PI.WBL.Cv.uh_inv hn
  obtain ⟨-, hγ2, hγi⟩ := PI.WBL.Cv.uh_inv hγ
  obtain ⟨ht1, -, hti⟩ := PI.WBL.Cv.uh_inv ht
  have hXU : (Matrix.of p1)⁻¹ * (Matrix.of p2)⁻¹ * (γ⁻¹ * t) ∈ UH (Hpk k r) :=
    PI.WBL.Cv.uh_mul (PI.WBL.Cv.uh_mul hhi hni) (PI.WBL.Cv.uh_mul hγi ht)
  have hYU : t⁻¹ * γ * Matrix.of p2 * Matrix.of p1 ∈ UH (Hpk k r) :=
    PI.WBL.Cv.uh_mul (PI.WBL.Cv.uh_mul (PI.WBL.Cv.uh_mul hti hγ) hn) hh
  have hXY : (Matrix.of p1)⁻¹ * (Matrix.of p2)⁻¹ * (γ⁻¹ * t) * (t⁻¹ * γ * Matrix.of p2 * Matrix.of p1)
      = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc t t⁻¹, ht1, Matrix.one_mul, ← Matrix.mul_assoc γ⁻¹ γ, hγ2, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.of p2)⁻¹ (Matrix.of p2), hn2, Matrix.one_mul, hh2]
  have hσ : σ ((Matrix.of p1)⁻¹ * (Matrix.of p2)⁻¹ * (γ⁻¹ * t))
      (σ (t⁻¹ * γ * Matrix.of p2 * Matrix.of p1) y) = y := by
    rw [← ContinuousLinearMap.comp_apply, ← hU.2.1 _ hXU _ hYU, hXY, hU.1,
      ContinuousLinearMap.one_apply]
  let LX : H →ₗᵢ[ℂ] H :=
    { toLinearMap := (σ ((Matrix.of p1)⁻¹ * (Matrix.of p2)⁻¹ * (γ⁻¹ * t))).toLinearMap
      norm_map' := hU.2.2 _ hXU }
  have hinner : ⟪σ ((Matrix.of p1)⁻¹ * (Matrix.of p2)⁻¹ * (γ⁻¹ * t)) w0, y⟫_ℂ =
      ⟪w0, σ (t⁻¹ * γ * Matrix.of p2 * Matrix.of p1) y⟫_ℂ := by
    conv_lhs => rw [← hσ]
    exact LX.inner_map_map w0 _
  rw [map_smulₛₗ, adjoint_pi hrep hun hp1]
  congr 1
  rw [map_mul, inner_conj_symm, hinner]
  rfl
end Formalism.FourierDecayAlt.P.S3dx6
