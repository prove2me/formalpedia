-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.derivBound_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:56:48.949918+00:00
-- url     : https://prove2.me/submissions/c5508e16-b119-415d-9fca-d304ff50723b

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
import Theorems.hex_69.hex_3d.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_norm_le_fNorm
import Theorems.hex_06.hex_36.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_continuous_mdet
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
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution {s : ℕ} (hs : 0 < s) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (Φ : Msq s → E) (A : ℝ) (hA : 0 ≤ A) (h : GermHyp C₁ s Φ A) (D : ℂ) (hD : D ≠ 0) :
    ∃ K : ℝ, DerivBound 0 {D} (fun Z => K * min 1 (‖Z‖ ^ (-A))) Φ := by
  obtain ⟨hsm, hbd⟩ := h
  obtain ⟨CK, hCK⟩ := hbd {D} isCompact_singleton (by simpa using hD.symm)
  set ρ : ℝ := ‖D‖ / (s.factorial : ℝ) with hρ
  have hρ0 : 0 < ρ := div_pos (norm_pos_iff.2 hD) (by exact_mod_cast Nat.factorial_pos s)
  refine ⟨|CK| * max 1 (ρ ^ (-A / s)), fun Z hZ => ?_⟩
  have hZD : mdet Z = D := hZ
  have hZ0 : mdet Z ≠ 0 := by rw [hZD]; exact hD
  have hopen : IsOpen {Z : Msq s | mdet Z ≠ 0} := isOpen_ne_fun (continuous_mdet _) continuous_const
  refine ⟨contDiffAt_infty.1 (hsm.contDiffAt (hopen.mem_nhds hZ0)) _, fun j hj => ?_⟩
  have hj0 : (j : ℝ) ≤ C₁ * (s : ℝ) ^ 2 := by
    have : j = 0 := Nat.le_zero.1 hj
    rw [this]
    simp only [Nat.cast_zero]
    positivity
  refine le_trans (hCK j hj0 Z hZ) ?_
  have hZne : Z ≠ 0 := by
    rintro rfl
    apply hZ0
    unfold mdet
    have h00 : (Matrix.of (0 : Msq s)) = (0 : Matrix (Fin s) (Fin s) ℂ) := rfl
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    rw [h00, Matrix.det_zero]
  have hpos : 0 < ‖Z‖ := norm_pos_iff.2 hZne
  have hle : fNorm Z ^ (-A) ≤ ‖Z‖ ^ (-A) := Real.rpow_le_rpow_of_nonpos hpos (norm_le_fNorm Z) (by linarith)
  have hdet : ρ ≤ ‖Z‖ ^ s := by
    have h1 := Matrix.det_le (A := Matrix.of Z) (abv := normAbv) (x := ‖Z‖)
      (fun i j => (norm_le_pi_norm (Z i) j).trans (norm_le_pi_norm Z i))
    have h2 : ‖D‖ ≤ (s.factorial : ℝ) * ‖Z‖ ^ s := by
      have : normAbv (Matrix.of Z).det = ‖D‖ := by rw [← hZD]; rfl
      rw [this] at h1
      simpa [nsmul_eq_mul] using h1
    rw [hρ, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos s)]
    linarith [h2, mul_comm (s.factorial : ℝ) (‖Z‖ ^ s)]
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hZA : ‖Z‖ ^ (-A) ≤ ρ ^ (-A / s) := by
    have e : ‖Z‖ ^ (-A) = (‖Z‖ ^ s) ^ (-A / s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      congr 1
      field_simp
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hρ0 hdet (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hmin : ‖Z‖ ^ (-A) ≤ max 1 (ρ ^ (-A / s)) * min 1 (‖Z‖ ^ (-A)) := by
    have hp : 0 ≤ ‖Z‖ ^ (-A) := Real.rpow_nonneg hpos.le _
    rcases le_total (‖Z‖ ^ (-A)) 1 with h1 | h1
    · rw [min_eq_right h1]
      exact le_mul_of_one_le_left hp (le_max_left _ _)
    · rw [min_eq_left h1, mul_one]
      exact hZA.trans (le_max_right _ _)
  calc CK * fNorm Z ^ (-A) ≤ |CK| * fNorm Z ^ (-A) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    _ ≤ |CK| * ‖Z‖ ^ (-A) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ ≤ |CK| * (max 1 (ρ ^ (-A / s)) * min 1 (‖Z‖ ^ (-A))) := mul_le_mul_of_nonneg_left hmin (abs_nonneg _)
    _ = _ := by ring
end Formalism.MainNotions.InterlacingSignCuts.Gm
