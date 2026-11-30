-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.SP.sqrt_asymp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:08:50.903561+00:00
-- url     : https://prove2.me/submissions/ebcd5cc2-c82a-4886-84c8-a98458f91095

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_62.hex_45.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_w_eq
import Theorems.hex_87.hex_24.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_cpow_half_sq
import Theorems.hex_84.hex_40.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_cpow_half_re_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Complex Filter
open scoped FourierTransform ContDiff SchwartzMap Real
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.SP
namespace Formalism.MainNotions.InterlacingSignCuts.SP
theorem _root_.solution (σ l : ℝ) (hσ : σ = 1 ∨ σ = -1) (hl : 0 < l) :
    ‖((π : ℂ) / ((1 - I * σ * l) / 2)) ^ (1 / 2 : ℂ) - ((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4))‖ ≤
      2 * √π / (l * √l) := by
  set x : ℂ := (π : ℂ) / ((1 - I * σ * l) / 2) with hx
  set A : ℂ := x ^ (1 / 2 : ℂ) with hA
  set s : ℝ := √(2 * π / l) with hs
  set B : ℂ := (s : ℂ) * cexp (I * (π * σ / 4)) with hB
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2c : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
  have hs2 : s ^ 2 = 2 * π / l := Real.sq_sqrt (by positivity)
  have hs2c : (s : ℂ) ^ 2 = 2 * π / l := by exact_mod_cast hs2
  have h2 : ((√2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    have : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Complex.ofReal_pow, this]; push_cast; rfl
  have hB2 : B ^ 2 = 2 * π / l * (σ * I) := by
    rw [hB, w_eq σ hσ, mul_pow, mul_pow, hs2c, h2]
    have : (1 + (σ : ℂ) * I) ^ 2 = 2 * (σ * I) := by
      have : (1 + (σ : ℂ) * I) ^ 2 = 1 + 2 * (σ * I) + σ ^ 2 * I ^ 2 := by ring
      rw [this, hσ2c, Complex.I_sq]; ring
    rw [this]; ring
  have hBre : B.re = s * (√2 / 2) := by
    rw [hB, w_eq σ hσ, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp
  have hd : (1 - I * σ * l : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hdiff : A ^ 2 - B ^ 2 = -(2 * π * σ * I) / (l * (1 - I * σ * l)) := by
    rw [hA, cpow_half_sq, hB2, hx]
    field_simp
    have : (σ : ℂ) * I * (1 - I * σ * l) = σ * I - σ ^ 2 * I ^ 2 * l := by ring
    ring_nf
    rw [hσ2c, Complex.I_sq]
    ring
  have hnd : l ≤ ‖(1 - I * σ * l : ℂ)‖ := by
    have h1 : |(1 - I * σ * l : ℂ).im| ≤ ‖(1 - I * σ * l : ℂ)‖ := Complex.abs_im_le_norm _
    have h3 : (1 - I * σ * l : ℂ).im = -(σ * l) := by simp
    rw [h3, abs_neg, abs_mul, abs_of_pos hl] at h1
    have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [this, one_mul] at h1
    exact h1
  have hnorm : ‖A ^ 2 - B ^ 2‖ ≤ 2 * π / l ^ 2 := by
    rw [hdiff, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Complex.norm_real]
    have : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [this, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hl.le]
    simp only [Complex.norm_ofNat, mul_one]
    rw [sq]
    gcongr
  have hsum : s * (√2 / 2) ≤ ‖A + B‖ := by
    calc s * (√2 / 2) = B.re := hBre.symm
      _ ≤ (A + B).re := by rw [Complex.add_re]; linarith [cpow_half_re_nonneg x]
      _ ≤ ‖A + B‖ := Complex.re_le_norm _
  have hprod : ‖A - B‖ * ‖A + B‖ = ‖A ^ 2 - B ^ 2‖ := by
    rw [← norm_mul]; congr 1; ring
  have hspos : 0 < s * (√2 / 2) := by positivity
  have hsval : s * (√2 / 2) = √π / √l := by
    rw [hs, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hfin : ‖A - B‖ * (√π / √l) ≤ 2 * π / l ^ 2 := by
    rw [← hsval]
    calc ‖A - B‖ * (s * (√2 / 2)) ≤ ‖A - B‖ * ‖A + B‖ := by gcongr
      _ = _ := hprod
      _ ≤ _ := hnorm
  have hsl : 0 < √l := Real.sqrt_pos.2 hl
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hll : √l * √l = l := Real.mul_self_sqrt hl.le
  have hpp : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have : ‖A - B‖ ≤ 2 * π / l ^ 2 / (√π / √l) := by
    rw [le_div_iff₀ (by positivity)]; exact hfin
  refine this.trans (le_of_eq ?_)
  field_simp
  nlinarith [hll, hpp]
end Formalism.MainNotions.InterlacingSignCuts.SP
