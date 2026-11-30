-- Prove2me | solution 1 for GlobalTheory.Amp.ExtPow.gram_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:37:42.799967+00:00
-- url     : https://prove2.me/submissions/192e42f9-440f-48c8-b266-ade6a12c1774

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_83.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberMulLeadingMinorLeTwoPow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a3.hex_c4.Thm_Formalism_HermitianLatticeCounting_P_exterior_power_bound
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3b.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_conjT
import Theorems.hex_d8.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_mulVec
import Theorems.hex_a8.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_UH
import Theorems.hex_5e.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_l
import Theorems.hex_db.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_r
import Theorems.hex_be.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_l
import Theorems.hex_8c.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_r
import Theorems.hex_16.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_l
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_r
import Theorems.hex_c0.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_l
import Theorems.hex_4a.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_r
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open ReciprocityTheory.ChartRestriction.DS.Xi.StepA (herm_add_l herm_add_r herm_sub_l herm_sub_r herm_smul_l herm_smul_r herm_zero_l herm_zero_r
  herm_UH Hpk_mulVec Hpk_conjT)
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.ExtPow
namespace GlobalTheory.Amp.ExtPow
theorem _root_.solution {n j : ℕ} (P P' : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (v v' : Fin j → Fin n → ℂ)
    (M : Matrix (Fin j) (Fin j) ℂ)
    (h : ∀ p ∈ P, ∀ p' ∈ P', ‖∑ a, ∑ b, (star (v a) ⬝ᵥ p.ofLp) * M a b * star (star (v' b) ⬝ᵥ p'.ofLp)‖ ≤ 2 * ‖p‖ * ‖p'‖) :
    gramProj P v * gramProj P' v' * ‖M.det‖ ≤ 2 ^ j := by
  have hA : ∀ (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (u : Fin j → Fin n → ℂ),
      ∃ A : Matrix (Fin j) (Fin n) ℂ, (Matrix.gram ℂ fun a => Q.starProjection (WithLp.toLp 2 (u a))) = A * Aᴴ ∧
        ∀ w : Fin n → ℂ, ∑ i, ‖w i‖ ^ 2 ≤ 1 → ∃ p ∈ Q, ‖p‖ ≤ 1 ∧ ∀ a, (A *ᵥ w) a = star (u a) ⬝ᵥ p.ofLp := by
    intro Q u
    refine ⟨Matrix.of fun a i => star ((Q.starProjection (WithLp.toLp 2 (u a))).ofLp i), ?_, ?_⟩
    · ext a b
      rw [Matrix.gram_apply, PiLp.inner_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      simp [Matrix.conjTranspose_apply, mul_comm]
    · intro w hw
      refine ⟨Q.starProjection (WithLp.toLp 2 w), Q.starProjection_apply_mem _, ?_, fun a => ?_⟩
      · refine (Q.norm_starProjection_apply_le _).trans ?_
        rw [EuclideanSpace.norm_eq]
        simpa using Real.sqrt_le_one.2 hw
      · have e1 : ⟪Q.starProjection (WithLp.toLp 2 (u a)), WithLp.toLp 2 w⟫_ℂ =
            ⟪WithLp.toLp 2 (u a), Q.starProjection (WithLp.toLp 2 w)⟫_ℂ := Q.inner_starProjection_left_eq_right _ _
        rw [PiLp.inner_apply, PiLp.inner_apply] at e1
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
        simpa [mul_comm] using e1
  obtain ⟨A, hA1, hA2⟩ := hA P v
  obtain ⟨A', hA1', hA2'⟩ := hA P' v'
  unfold gramProj
  rw [hA1, hA1']
  apply Formalism.HermitianLatticeCounting.P.exterior_power_bound j n A A' M
  intro w₁ w₂ h₁ h₂
  obtain ⟨p, hp, hp1, hp2⟩ := hA2 w₁ h₁
  obtain ⟨p', hp', hp1', hp2'⟩ := hA2' w₂ h₂
  simp only [hp2, hp2']
  refine (h p hp p' hp').trans ?_
  have := norm_nonneg p
  have := norm_nonneg p'
  nlinarith [mul_le_mul hp1 hp1' this zero_le_one]
end GlobalTheory.Amp.ExtPow
