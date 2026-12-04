-- Prove2me | solution 1 for Formalism.L2.SG.flagStabilizerModel.mp_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:52:53.512146+00:00
-- url     : https://prove2.me/submissions/58854091-56bb-4130-92bd-96cc3a2d13df

import Definitions.hex_da.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelFourth
import Definitions.hex_c9.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelFifth
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_db.hex_3e.Thm_Formalism_FourierDecayAlt_P_B4_hpk_isUnit
import Theorems.hex_f3.hex_11.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_continuous_radial_phi
import Theorems.hex_4e.hex_60.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_low_coord
import Theorems.hex_ba.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoF_meas
import Theorems.hex_4d.hex_d8.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoF_unique
import Theorems.hex_14.hex_90.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_uMap_mul
import Theorems.hex_6e.hex_e0.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_uMap_one
import Theorems.hex_e5.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_eq_low
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9c.hex_10.Thm_Formalism_L2_SG_HermitianMatrixIdentities_hpk_isUnit
import Theorems.hex_b4.hex_37.Thm_Formalism_L2_SG_HermitianMatrixIdentities_zhat_uMap
import Theorems.hex_95.hex_4f.Thm_Formalism_L2_SG_Pf_RootHaarLoc_rootCoords_psiG
import Theorems.hex_6f.hex_83.Thm_Formalism_L2_SG_Pf_RootHaarLoc_zhat_inv
import Theorems.hex_f5.hex_a6.Thm_Formalism_L2_SG_lowerTriangularModel_isUnit_low
import Theorems.hex_be.hex_6e.Thm_Formalism_L2_SG_lowerTriangularModel_linv_mp
import Theorems.hex_31.hex_52.Thm_Formalism_L2_SG_monomialWeightModel_low_R_mono
import Theorems.hex_ef.hex_fb.Thm_Formalism_L2_SG_monomialWeightModel_mono_mul_inv
import Theorems.hex_c6.hex_f8.Thm_Formalism_L2_SG_unitMultiplierModel_Rm_mp
import Theorems.hex_59.hex_78.Thm_Formalism_MainNotions_BigCellDensity_Tinv_Tmap
import Theorems.hex_41.hex_79.Thm_Formalism_MainNotions_BigCellDensity_Tinv_mp
import Theorems.hex_26.hex_31.Thm_Formalism_MainNotions_BigCellDensity_Tmap_mp
import Theorems.hex_5f.hex_e0.Thm_Formalism_MainNotions_BigCellDensity_good_of
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_c1.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_bsetting_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_64.hex_a7.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpk_isUnit
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_2b.hex_8e.Thm_PI_WBL_Cv_n_inv
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.QnWCellW.cN_val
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
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.flagStabilizerModel
open Formalism.MainNotions.BigCellDensity Formalism.FourierDecayAlt.P.Dx2.Rad Formalism.L2.SG.monomialWeightModel Formalism.L2.SG.unitMultiplierModel
variable {r : ℕ} (pN : Formalism.MainNotions.S.Point ℂ (r + 1))
local notation "W" => wPt pN
namespace Formalism.L2.SG.flagStabilizerModel
theorem _root_.solution {k0 : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r Wp Wq) {δ : Formalism.FourierDecayAlt.B.Mat (k0 + 1) r}
    (hδ : δ ∈ Formalism.FourierDecayAlt.B.GV (k0 + 1) r) {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
    (hdm : ∀ q : Formalism.FourierDecayAlt.C2.Lstidx W, ‖d (W q.1.1)‖ = ‖d (W q.1.2)‖)
    (hZ : Zhat (k0 + 1) r Ds.z Ds.z' δ = Formalism.FourierDecayAlt.C2.monoP W d) (μ : Measure (Mt (k0 + 1) r))
    (hconc : μ {x | Matrix.of x ∉ Formalism.FourierDecayAlt.C6.Rset δ} = 0) (c : ℝ≥0∞)
    (hmap : μ.map (fun x => Formalism.MainNotions.S.rootCoords (k0 + 1) r Ds.z' pN (Matrix.of.symm (δ⁻¹ * Matrix.of x * δ))) =
      c • volume) :
    μ = c • Formalism.FourierDecayAlt.D.muR Ds δ W := by
  have hzS : Formalism.FourierDecayAlt.C2.StdZ (k0 + 1) r Ds.z := ⟨Ds.z_mem, Ds.T_pos⟩
  have hz'S : Formalism.FourierDecayAlt.C2.StdZ (k0 + 1) r Ds.z' := ⟨Ds.z'_mem, Ds.T'_pos⟩
  have hG := good_of Ds hδ hd hZ
  have hu : IsUnit δ.det := ((uHGroup _ (Hpk (k0 + 1) r) Formalism.L2.SG.HermitianMatrixIdentities.hpk_isUnit).2.2 δ hδ).1
  have hδi : δ⁻¹ ∈ Formalism.FourierDecayAlt.B.GV (k0 + 1) r := ((uHGroup _ (Hpk (k0 + 1) r) Formalism.L2.SG.HermitianMatrixIdentities.hpk_isUnit).2.2 δ hδ).2
  obtain ⟨Ds', hD1, hD2⟩ := Formalism.MainNotions.S.Pv.AmpDDPf.bsetting_of (k0 + 1) r (by omega) Ds.z' Ds.z hz'S hzS
  set d' : Fin (r + 1) → ℂ := fun a => star (d (W a)) with hd'def
  have hd' : ∀ a, d' a ≠ 0 := fun a => star_ne_zero.2 (hd _)
  have hZ' : Zhat (k0 + 1) r Ds'.z Ds'.z' δ⁻¹ = Formalism.FourierDecayAlt.C2.monoP W d' := by
    ext i a
    rw [hD1, hD2, Formalism.L2.SG.Pf.RootHaarLoc.zhat_inv Ds.z Ds.z' hδ hu i a, hZ]
    simp only [Formalism.FourierDecayAlt.C2.monoP, Matrix.of_apply, hd'def]
    by_cases hai : a = W i
    · have hia : i = W a := by rw [hai, wPt_invol]
      rw [if_pos hai, if_pos hia]
      all_goals (try (rw [hai, wPt_invol]))
    · have hia : ¬ i = W a := fun h => hai (by rw [h, wPt_invol])
      rw [if_neg hai, if_neg hia, star_zero]
  have hG' := good_of Ds' hδi hd' hZ'

  set φ : Mt (k0 + 1) r → Formalism.FourierDecayAlt.C2.Lstidx W → ℂ := phi0 Ds W with hφ
  set φ' : Mt (k0 + 1) r → Formalism.FourierDecayAlt.C2.Lstidx W → ℂ :=
    fun x => phi0 Ds' W (Matrix.of.symm (δ⁻¹ * Matrix.of x * δ)) with hφ'
  have hφc : Continuous φ := continuous_radial_phi Ds
  have hφ'c : Continuous φ' := by
    refine (continuous_radial_phi Ds').comp ?_
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

  have hRinv : ∀ x : Mt (k0 + 1) r, Matrix.of x ∈ Formalism.FourierDecayAlt.C6.Rset δ →
      δ⁻¹ * Matrix.of x * δ ∈ Formalism.FourierDecayAlt.C6.Rset δ⁻¹ := by
    intro x hx
    refine ⟨hx.2, ?_⟩
    rw [Matrix.nonsing_inv_nonsing_inv _ hu]
    have : δ * (δ⁻¹ * Matrix.of x * δ) * δ⁻¹ = Matrix.of x := by
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    rw [this]
    exact hx.1

  have hroot : ∀ x : Mt (k0 + 1) r, Matrix.of x ∈ Formalism.FourierDecayAlt.C6.Rset δ →
      Formalism.MainNotions.S.rootCoords (k0 + 1) r Ds.z' pN (Matrix.of.symm (δ⁻¹ * Matrix.of x * δ)) = Tmap pN (φ' x) := by
    intro x hx
    have hm := hRinv x hx
    have e2 := u_eq_low Ds' hδi hd' hG' hm
    have hρ := rhoF_unique Ds' hδi hd' hG' (φ' x) hm (by
      rw [← Matrix.conjTranspose_conjTranspose (Formalism.FourierDecayAlt.C2.uMap _ _ _ _), e2])
    have h1 := Formalism.L2.SG.Pf.RootHaarLoc.rootCoords_psiG Ds'.z Ds' rfl pN hδi hd' hZ' (Tmap pN (φ' x))
    rw [Tinv_Tmap, ← hρ, hD1] at h1
    exact h1

  have hkey : ∀ x : Mt (k0 + 1) r, Matrix.of x ∈ Formalism.FourierDecayAlt.C6.Rset δ →
      φ x = Formalism.L2.SG.lowerTriangularModel.linv W (Rm pN d (φ' x)) := by
    intro x hx
    have hm := hRinv x hx
    have e1 := u_eq_low Ds hδ hd hG hx
    have e2 := u_eq_low Ds' hδi hd' hG' hm
    have zh := Formalism.L2.SG.HermitianMatrixIdentities.zhat_uMap hzS hz'S hδ hx.1 hx.2
    have hinv : Formalism.FourierDecayAlt.C2.uMap (k0 + 1) r Ds.z (Matrix.of x)⁻¹ = (Formalism.FourierDecayAlt.C2.uMap (k0 + 1) r Ds.z (Matrix.of x))⁻¹ := by
      have hxu : IsUnit (Matrix.of x).det := ((uHGroup _ (Hpk (k0 + 1) r) Formalism.L2.SG.HermitianMatrixIdentities.hpk_isUnit).2.2 _ hx.1.1).1
      have hm1 := uMap_mul Ds hx.1 (PI.WBL.Cv.n_inv hx.1)
      rw [Matrix.mul_nonsing_inv _ hxu, uMap_one _ hzS] at hm1
      exact (Matrix.inv_eq_right_inv hm1.symm).symm
    have e1' : (Formalism.FourierDecayAlt.C2.uMap (k0 + 1) r Ds.z (Matrix.of x))ᴴ = low W (φ x) := e1
    have e2' : (Formalism.FourierDecayAlt.C2.uMap (k0 + 1) r Ds'.z (δ⁻¹ * Matrix.of x * δ))ᴴ = low W (φ' x) := e2
    have hU : Formalism.FourierDecayAlt.C2.uMap (k0 + 1) r Ds.z (Matrix.of x) = (low W (φ x))ᴴ := by
      rw [← e1', Matrix.conjTranspose_conjTranspose]
    have hU' : Formalism.FourierDecayAlt.C2.uMap (k0 + 1) r Ds.z' (δ⁻¹ * Matrix.of x * δ) = (low W (φ' x))ᴴ := by
      rw [← hD1, ← e2', Matrix.conjTranspose_conjTranspose]
    rw [hU', hinv, hU, hZ, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose] at zh

    have h1 : low W (Rm pN d (φ' x)) * Formalism.FourierDecayAlt.C2.monoP W d = (low W (φ x))⁻¹ * Formalism.FourierDecayAlt.C2.monoP W d := by
      rw [low_R_mono pN d hd, zh]
    have h2 : low W (Rm pN d (φ' x)) = (low W (φ x))⁻¹ := by
      have := congrArg (· * Formalism.FourierDecayAlt.C2.monoP (wPt pN).symm (fun j => (d ((wPt pN).symm j))⁻¹)) h1
      simp only [Matrix.mul_assoc, mono_mul_inv pN d hd, Matrix.mul_one] at this
      exact this
    have hlu : IsUnit (low W (φ x)).det := Formalism.L2.SG.lowerTriangularModel.isUnit_low W _
    have h3 : low W (φ x) = (low W (Rm pN d (φ' x)))⁻¹ := by
      rw [h2, Matrix.nonsing_inv_nonsing_inv _ hlu]
    funext q
    rw [← low_coord W (φ x) q, h3]
    rfl

  have hae : ∀ᵐ x ∂μ, Matrix.of x ∈ Formalism.FourierDecayAlt.C6.Rset δ := ae_iff.2 hconc
  have hB : μ.map φ' = c • volume := by
    have hA : μ.map (Tmap pN ∘ φ') = c • volume := by
      rw [← hmap]
      refine Measure.map_congr ?_
      filter_upwards [hae] with x hx
      exact (hroot x hx).symm
    have hTm : Measurable (Tmap pN) := (Tmap_mp pN).measurable
    have e : φ' = Tinv pN ∘ (Tmap pN ∘ φ') := by
      funext x; simp [Tinv_Tmap]
    rw [e, ← Measure.map_map (Tinv_mp pN).measurable (hTm.comp hφ'c.measurable), hA, Measure.map_smul,
      (Tinv_mp pN).map_eq]
  have hC : μ.map φ = c • volume := by
    have hlinv := Formalism.L2.SG.lowerTriangularModel.linv_mp W
    have hR := Rm_mp pN d hd hdm
    rw [Measure.map_congr (g := Formalism.L2.SG.lowerTriangularModel.linv W ∘ Rm pN d ∘ φ') (by
      filter_upwards [hae] with x hx
      exact hkey x hx)]
    rw [← Measure.map_map hlinv.measurable (hR.measurable.comp hφ'c.measurable),
      ← Measure.map_map hR.measurable hφ'c.measurable, hB, Measure.map_smul, hR.map_eq, Measure.map_smul,
      hlinv.map_eq]
  have hrho := rhoF_meas Ds hδ hd hG
  have hD : μ = μ.map ((fun y => Matrix.of.symm (rhoF Ds δ W y)) ∘ φ) := by
    conv_lhs => rw [← Measure.map_id (μ := μ)]
    refine Measure.map_congr ?_
    filter_upwards [hae] with x hx
    have hρ := rhoF_unique Ds hδ hd hG (φ x) hx (by
      rw [← Matrix.conjTranspose_conjTranspose (Formalism.FourierDecayAlt.C2.uMap _ _ _ _), u_eq_low Ds hδ hd hG hx]
      rfl)
    show x = Matrix.of.symm (rhoF Ds δ W (φ x))
    rw [← hρ]
    rfl
  rw [hD, ← Measure.map_map hrho hφc.measurable, hC, Measure.map_smul]
  rfl
end Formalism.L2.SG.flagStabilizerModel
