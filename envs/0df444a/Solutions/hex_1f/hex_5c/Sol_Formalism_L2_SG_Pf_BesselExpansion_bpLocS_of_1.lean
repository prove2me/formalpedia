-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.bpLocS_of_1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:10:21.867489+00:00
-- url     : https://prove2.me/submissions/1d690781-51d2-4dd6-9b7b-33859a2342fb

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Theorems.hex_5b.hex_2c.Thm_Formalism_L2_SG_Pf_BesselExpansion_gap_transfer
import Theorems.hex_b2.hex_54.Thm_Formalism_L2_SG_Pf_BesselExpansion_gap_mono
import Theorems.hex_19.hex_fa.Thm_Formalism_L2_SG_Pf_BesselExpansion_pow_cost
import Theorems.hex_70.hex_27.Thm_Formalism_L2_SG_Pf_BesselExpansion_frames_factor_le
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution {Ch Cg dist dinf C CA Cgf Cf : ℝ} {A e : ℕ} (hCg : 2 ≤ Cg) (he : 4 ≤ e)
    (hA : (A : ℝ) ≤ CA * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) (hCf : 0 ≤ Cf)
    (hgap : Cgf * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
        (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) ≤
      Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
        (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) -
        2 * dinf)
    (hFr : Formalism.MainNotions.OnePlaceEstimates.FrameBesselBound D Cgf Cf) (hB : BpLoc1 D Ch Cg dist dinf A C e) :
    BpLocS D Ch Cg dist dinf A (C + 2 * Ch * Cf + Ch * CA) e := by
  intro T T' b v L f μsec hP p hp
  obtain ⟨⟨hLoc, hdist, hKF, hSec, hT, hT'⟩, hdinf⟩ := hP
  obtain ⟨hk1, hε, hc, hκN, hκN', hStd, hTz, hTz'⟩ := hLoc
  obtain ⟨-, -, -, hka0, hkaU, hkaL, -, -, -, -, hlamb, -, -, hAll, hGap, -, -⟩ := id hStd
  set M : ℝ := ((2 * D.R.rS + 2 : ℕ) : ℝ) with hM
  have hkne : kaRe D ≠ 0 := hka0.ne'

  have hb8 : 8 ≤ b := by
    have hne : (⟨0, by omega⟩ : Fin (2 * D.R.rS + D.R.k + 1)) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    have g := hAll _ _ hne
    have a0 := hlamb ⟨0, by omega⟩
    have a1 := hlamb ⟨1, by omega⟩
    have hM2 : (2 : ℝ) ≤ M := by rw [hM]; norm_cast; omega
    have hM8 : (8 : ℝ) ≤ M ^ 3 := by nlinarith
    have hs := (abs_sub _ _).trans (add_le_add a0 a1)
    nlinarith
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hCh : 0 ≤ Ch := by
    by_contra hneg
    push_neg at hneg
    have hlt : b ^ Ch < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hneg
    have h1 : kaRe D < 1 := lt_of_le_of_lt hkaU hlt
    have h2 : (kaRe D)⁻¹ < 1 := lt_of_le_of_lt hkaL hlt
    have h3 : kaRe D * (kaRe D)⁻¹ < 1 * 1 := mul_lt_mul'' h1 h2 hka0.le (inv_nonneg.2 hka0.le)
    rw [mul_inv_cancel₀ hkne, one_mul] at h3
    exact lt_irrefl _ h3
  have hgapL := gap_mono (gap_transfer hGap hdinf) hgap
  obtain ⟨L₁, f₁, hε1, hlam1, hu1, hu1', hc1, hκ1, hκ1', hz1, hz1', hKF1, hrest⟩ :=
    hFr L f (kaRe D) (kaRe D)⁻¹ (kaRe D ^ D.R.rS) hka0 (inv_pos.2 hka0) (pow_pos hka0 _) hc hκN hκN' hε
      hgapL hKF
  obtain ⟨μsec₁, hSec1, K₁, hK1, hJ1, hpts⟩ := hrest μsec hSec
  rw [← hT, ← hT'] at hp ⊢
  obtain ⟨γ₁, -, hG1, -, hW2⟩ := hpts p hp
  have hkq : (kaRe D ^ D.R.rS) ^ 2 * (1 / kaRe D) ^ (2 * D.R.rS) = 1 := by
    rw [one_div, inv_pow, ← pow_mul, mul_comm D.R.rS 2, mul_inv_cancel₀ (pow_ne_zero _ hkne)]
  have e1 : Tz D.R.k D.R.rS L₁.z * (1 / kaRe D) ^ (2 * D.R.rS) =
      Tz D.R.k D.R.rS L.z * (kaRe D / kaRe D) ^ (2 * D.R.rS) := by
    rw [hz1, div_self hkne, one_pow, mul_one]
    linear_combination (Tz D.R.k D.R.rS L.z) * hkq
  have e1' : Tz D.R.k D.R.rS L₁.z' * (1 / kaRe D) ^ (2 * D.R.rS) =
      Tz D.R.k D.R.rS L.z' * (kaRe D / kaRe D) ^ (2 * D.R.rS) := by
    rw [hz1', div_self hkne, one_pow, mul_one]
    linear_combination (Tz D.R.k D.R.rS L.z') * hkq
  have hPl1 : PlaceOK1 D Ch Cg b dist dinf v L₁ f₁ μsec₁ := by
    refine ⟨⟨hk1, hε1.trans hε, ?_, hκ1, hκ1', ?_, ?_, ?_⟩, by rw [hlam1]; exact hdist,
      by rw [hlam1]; exact hdinf, hKF1, hSec1⟩
    · rw [hc1, inv_mul_cancel₀ hkne]
    · rw [hε1, hu1, hu1', e1, e1']
      exact hStd
    · rw [one_pow, mul_one, hz1]
      have : (kaRe D ^ D.R.rS) ^ 2 * Tz D.R.k D.R.rS L.z = Tz D.R.k D.R.rS L.z * kaRe D ^ (2 * D.R.rS) := by ring
      linarith
    · rw [one_pow, mul_one, hz1']
      have : (kaRe D ^ D.R.rS) ^ 2 * Tz D.R.k D.R.rS L.z' = Tz D.R.k D.R.rS L.z' * kaRe D ^ (2 * D.R.rS) := by ring
      linarith
  have hc0 : 0 < (kaRe D)⁻¹ ^ (2 * D.R.rS * (D.R.rS + 1)) * (kaRe D ^ D.R.rS) ^ (4 * (D.R.rS + 1)) := by positivity
  have hG1ne : Gpt (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') γ₁ ≠ 0 := by
    rw [hG1]
    exact mul_ne_zero hc0.ne' hp
  have hB1 := hB b v L₁ f₁ μsec₁ hPl1 γ₁ hG1ne

  set G := Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p with hGdef
  set c := (kaRe D)⁻¹ ^ (2 * D.R.rS * (D.R.rS + 1)) * (kaRe D ^ D.R.rS) ^ (4 * (D.R.rS + 1)) with hcdef
  set Fr := max (kaRe D)⁻¹ (kaRe D)⁻¹⁻¹ ^ (Cf * M ^ 2) * max (kaRe D ^ D.R.rS) (kaRe D ^ D.R.rS)⁻¹ ^ (Cf * M)
    with hFrdef
  have hFr0 : 0 ≤ Fr := by positivity
  have hFrle : Fr ≤ b ^ (2 * Ch * Cf * M ^ e) :=
    frames_factor_le hb1 hka0 hkaU hkaL hCh hCf (by omega)
  have hcinv : c⁻¹ = (kaRe D)⁻¹ ^ (2 * D.R.rS * (D.R.rS + 1)) := by
    have hpow : (kaRe D ^ D.R.rS) ^ (4 * (D.R.rS + 1)) =
        kaRe D ^ (2 * D.R.rS * (D.R.rS + 1)) * kaRe D ^ (2 * D.R.rS * (D.R.rS + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have hc' : c = kaRe D ^ (2 * D.R.rS * (D.R.rS + 1)) := by
      rw [hcdef, hpow, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hkne), one_mul]
    rw [hc', inv_pow]
  have hN : ((2 * D.R.rS * (D.R.rS + 1) : ℕ) : ℝ) ≤ M ^ 2 := by
    rw [hM]
    push_cast
    nlinarith
  have hcb : max 1 c⁻¹ ≤ b ^ (Ch * M ^ 2) := by
    refine max_le (Real.one_le_rpow hb1 (mul_nonneg hCh (by positivity))) ?_
    rw [hcinv]
    calc (kaRe D)⁻¹ ^ (2 * D.R.rS * (D.R.rS + 1)) ≤ (b ^ Ch) ^ (2 * D.R.rS * (D.R.rS + 1)) :=
          pow_le_pow_left₀ (inv_nonneg.2 hka0.le) hkaL _
      _ = b ^ (Ch * ((2 * D.R.rS * (D.R.rS + 1) : ℕ) : ℝ)) := by
          rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
      _ ≤ b ^ (Ch * M ^ 2) := Real.rpow_le_rpow_of_exponent_le hb1 (mul_le_mul_of_nonneg_left hN hCh)
  have hmax : max 1 (1 / (c * G)) ≤ max 1 c⁻¹ * max 1 (1 / G) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) ?_
    have hc0' : 0 ≤ c⁻¹ := inv_nonneg.2 hc0.le
    calc 1 / (c * G) = c⁻¹ * (1 / G) := by rw [one_div, mul_inv, one_div]
      _ ≤ c⁻¹ * max 1 (1 / G) := mul_le_mul_of_nonneg_left (le_max_right _ _) hc0'
      _ ≤ max 1 c⁻¹ * max 1 (1 / G) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))
  have hpowA : max 1 (1 / (c * G)) ^ A ≤ b ^ (Ch * CA * M ^ e) * max 1 (1 / G) ^ A := by
    calc max 1 (1 / (c * G)) ^ A ≤ (max 1 c⁻¹ * max 1 (1 / G)) ^ A :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax A
      _ = max 1 c⁻¹ ^ A * max 1 (1 / G) ^ A := mul_pow _ _ _
      _ ≤ (b ^ (Ch * M ^ 2)) ^ A * max 1 (1 / G) ^ A :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hcb A)
            (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      _ ≤ b ^ (Ch * CA * M ^ e) * max 1 (1 / G) ^ A :=
          mul_le_mul_of_nonneg_right (pow_cost hb1 hCh he hA)
            (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hreal : Fr * (b ^ (C * M ^ e) * max 1 (1 / (c * G)) ^ A) ≤
      b ^ ((C + 2 * Ch * Cf + Ch * CA) * M ^ e) * max 1 (1 / G) ^ A := by
    have hsplit : b ^ ((C + 2 * Ch * Cf + Ch * CA) * M ^ e) =
        b ^ (2 * Ch * Cf * M ^ e) * (b ^ (C * M ^ e) * b ^ (Ch * CA * M ^ e)) := by
      rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
      congr 1
      ring
    rw [hsplit]
    have hbC : 0 ≤ b ^ (C * M ^ e) := Real.rpow_nonneg hb0.le _
    calc Fr * (b ^ (C * M ^ e) * max 1 (1 / (c * G)) ^ A)
        ≤ b ^ (2 * Ch * Cf * M ^ e) * (b ^ (C * M ^ e) * (b ^ (Ch * CA * M ^ e) * max 1 (1 / G) ^ A)) :=
          mul_le_mul hFrle (mul_le_mul_of_nonneg_left hpowA hbC)
            (mul_nonneg hbC (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) (Real.rpow_nonneg hb0.le _)
      _ = _ := by ring
  have hK1ne : ENNReal.ofReal K₁ ≠ 0 := (ENNReal.ofReal_pos.2 hK1).ne'
  have hB1' := hB1
  rw [hG1, hJ1] at hB1'
  have key : ENNReal.ofReal K₁ * (ENNReal.ofReal (ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z)
      (Tz D.R.k D.R.rS L.z') p) * orbSq L f p) ≤
      ENNReal.ofReal K₁ * (ENNReal.ofReal (b ^ ((C + 2 * Ch * Cf + Ch * CA) * M ^ e) * max 1 (1 / G) ^ A) *
        jNorm2 L f μsec) := by
    calc _ ≤ ENNReal.ofReal Fr * (ENNReal.ofReal (ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L₁.z)
          (Tz D.R.k D.R.rS L₁.z') γ₁) * orbSq L₁ f₁ γ₁) := hW2
      _ ≤ ENNReal.ofReal Fr * (ENNReal.ofReal (b ^ (C * M ^ e) * max 1 (1 / (c * G)) ^ A) *
          (ENNReal.ofReal K₁ * jNorm2 L f μsec)) := by gcongr
      _ = ENNReal.ofReal K₁ * (ENNReal.ofReal (Fr * (b ^ (C * M ^ e) * max 1 (1 / (c * G)) ^ A)) *
          jNorm2 L f μsec) := by
          rw [ENNReal.ofReal_mul hFr0]
          ring
      _ ≤ _ := by gcongr
  exact (ENNReal.mul_le_mul_iff_right hK1ne ENNReal.ofReal_ne_top).1 key
end Formalism.L2.SG.Pf.BesselExpansion
