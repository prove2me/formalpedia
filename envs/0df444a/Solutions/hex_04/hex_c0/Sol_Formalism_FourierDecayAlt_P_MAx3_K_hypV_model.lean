-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.K.hypV_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:01:49.280843+00:00
-- url     : https://prove2.me/submissions/795cab28-d991-4d81-8852-2af92bf764c3

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_26.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_kap_comm_DG
import Theorems.hex_04.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx3_K_hypV_closure
import Theorems.hex_48.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx3_K_vgen_DD_A
import Theorems.hex_30.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx3_K_vgen_DD_R
import Theorems.hex_fb.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx3_K_vgen_DbD_A
import Theorems.hex_63.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx3_K_vgen_DbD_R
import Theorems.hex_76.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_K_drv_eq
import Theorems.hex_22.hex_a8.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_K_vgen__bi_R_cd9e7f0c941d
import Theorems.hex_be.hex_c7.Thm_Formalism_FourierDecayAlt_P_MAx3_K_hatvDG
import Theorems.hex_e2.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_K_ruleSSv_SS
import Theorems.hex_77.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx3_K_ruleSSv_SSs
import Theorems.hex_48.hex_ab.Thm_Formalism_FourierDecayAlt_P_inverseCommutators
import Theorems.hex_ed.hex_74.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_bi_d56c9be81408
import Theorems.hex_7d.hex_64.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_i_b8c0bb40777f
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_b8.hex_76.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_bi_189708a67289
import Theorems.hex_99.hex_c8.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_i_b966c50babe5
import Theorems.hex_29.hex_7c.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_bi_ff10c4ded450
import Theorems.hex_02.hex_fc.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_i_e9f2f11151ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL
include hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.K
theorem _root_.solution : HypV L (Submonoid.closure (bddSet P L)) := by
  have gen : ∀ {x}, x ∈ bddSet P L → x ∈ Submonoid.closure (bddSet P L) := fun h => Submonoid.subset_closure h
  have mDD : L.D * L.Dbi ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have mDbD : L.Db * L.Di ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have mζi : L.ζi ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have mζbi : L.ζbi ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have hdrv : L.Dr * L.Dbi ∈ Submonoid.closure (bddSet P L) := by
    rw [drv_eq]; exact Submonoid.mul_mem _ (gen mDD) (gen mζi)
  have hInv := fun Y => Formalism.FourierDecayAlt.P.inverseCommutators _ P.r L Y
  refine hypV_closure (bddSet P L) ?_ ?_ hdrv
  · rintro b ((((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨0, fun Y => by rw [add_zero]; exact (hInv Y).2.2.2.2.2.1.symm⟩
      · exact ⟨0, fun Y => by rw [add_zero]; exact (hInv Y).2.2.1.symm⟩
      · exact ⟨1, vgen_DD_A L⟩
      · exact ⟨-1, vgen_DbD_A L⟩
    · exact ⟨0, fun Y => by rw [add_zero]; exact (kap_comm_DG P f (hatvDG hL Y).1).symm⟩
    · exact ⟨-1, fun Y => by rw [← sub_eq_add_neg]; exact (ruleSSv_SS hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).1⟩
    · exact ⟨1, fun Y => (ruleSSv_SSs hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).1⟩
  · rintro b ((((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)) Y
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨0, [], by simp, by rw [add_zero]; simpa using (hInv Y).2.2.2.2.2.2.1.symm⟩
      · refine ⟨0, _, ?_, vgen_ζbi_R L Y⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact gen mDD
        · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (gen mζi) (gen mζbi)) (gen mDD)
      · refine ⟨1, [(L.TT, L.D * L.Dbi * (L.Dr * L.Dbi), Y + 1)], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hx]; exact Submonoid.mul_mem _ (gen mDD) hdrv
        · rw [vgen_DD_R]; simp
      · refine ⟨-1, [(-L.TT, L.Db * L.Di * (L.Dr * L.Dbi), Y + -1)], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hx]; exact Submonoid.mul_mem _ (gen mDbD) hdrv
        · rw [vgen_DbD_R]; simp
    · exact ⟨0, [], by simp, by rw [add_zero]; simpa using (kap_comm_DG P f (hatvDG hL Y).2).symm⟩
    · exact ⟨-1, [], by simp, by rw [← sub_eq_add_neg]; simpa using
        (ruleSSv_SS hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).2⟩
    · exact ⟨1, [], by simp, by simpa using (ruleSSv_SSs hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).2⟩
end Formalism.FourierDecayAlt.P.MAx3.K
