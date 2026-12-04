-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.comp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:11:40.180364+00:00
-- url     : https://prove2.me/submissions/650e5feb-6faa-4556-a21a-e33ea94ab0bb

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
import Theorems.hex_47.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_Wq_pos
import Theorems.hex_61.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_sq
import Theorems.hex_f7.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_th_le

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (hTT : 0 ≤ P.TT) (ε σ : ℝ) (n : ℕ) (hε : 0 < ε) (hσ : (n : ℝ) ≤ σ) (c : ℝ) (z : ℂ)
    (q : Qp P.r P.TT) :
    LE.th ε σ (Gq P q) * (Wq P q ^ n * c) * ‖z‖ ^ 2 ≤ |c| * (ε⁻¹) ^ n * (‖z‖ * Dabs q ^ n) ^ 2 := by
  have hG := Gq_pos P q
  have hth0 : 0 ≤ LE.th ε σ (Gq P q) := by unfold LE.th; positivity
  have hW : Wq P q ^ n * Gq P q ^ n = Dabs q ^ (2 * n) := by rw [pow_mul, Dabs_sq hTT, mul_pow, mul_comm]
  have hth := th_le ε σ (Gq P q) n hε hG hσ
  have hWn : 0 ≤ Wq P q ^ n := pow_nonneg (MAx3.Wq_pos P hTT q).le n
  have hc : 0 ≤ |c| := abs_nonneg c
  calc LE.th ε σ (Gq P q) * (Wq P q ^ n * c) * ‖z‖ ^ 2 ≤ LE.th ε σ (Gq P q) * (Wq P q ^ n * |c|) * ‖z‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hth0
        exact mul_le_mul_of_nonneg_left (le_abs_self c) hWn
    _ ≤ (ε⁻¹) ^ n * Gq P q ^ n * (Wq P q ^ n * |c|) * ‖z‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hth (mul_nonneg hWn hc)
    _ = |c| * (ε⁻¹) ^ n * (‖z‖ ^ 2 * (Wq P q ^ n * Gq P q ^ n)) := by ring
    _ = _ := by rw [hW]; ring
end Formalism.FourierDecayAlt.P.MAx3.I4
