-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx6.Link.budget0_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:43:50.297178+00:00
-- url     : https://prove2.me/submissions/3adfeea8-73a8-4dfc-88c3-890af2e8f160

import Mathlib
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_a6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryU1Plain
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_fd.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Development
import Definitions.hex_cd.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_DegPderivMul
import Definitions.hex_d5.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Expand
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_51.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactlySupportedBanachModel
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_ce.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WirtingerIntegrationByParts
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx6 Formalism.FourierDecayAlt.P.JCTx6.Link
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.JCTx6.Link
theorem _root_.solution (R n N r Cc A₀ : ℝ) (hR1 : 1 ≤ R) (hnR : R ≤ n) (hr : r ≤ n) (hr0 : 0 ≤ r) (hN : 0 ≤ N)
    (hCc : 150 ≤ Cc) (h : Cc * R ^ 4 * (N * n ^ 2 + n ^ 3) ≤ A₀) :
    (127 * R ^ 3 * (N * n ^ 2 + n ^ 3) + 1) + 2 * R * (5 + 3 * R * (N + 2) * n + N * r) ≤ A₀ := by
  have hn1 : 1 ≤ n := le_trans hR1 hnR
  have hR0 : 0 ≤ R := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hRR : R ≤ R ^ 2 := by nlinarith
  have hR24 : R ^ 2 ≤ R ^ 4 := by nlinarith
  have hR34 : R ^ 3 ≤ R ^ 4 := by nlinarith [pow_nonneg hR0 3]
  have hn13 : n ≤ n ^ 3 := by nlinarith
  have hn12 : n ≤ n ^ 2 := by nlinarith
  have hS0 : 0 ≤ N * n ^ 2 + n ^ 3 := by positivity
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have e1 : 1 + 10 * R + 12 * (R ^ 2 * n) ≤ 23 * (R ^ 2 * n) := by nlinarith
  have e2 : R ^ 2 * n ≤ R ^ 4 * n ^ 3 := mul_le_mul hR24 hn13 hn0 hR4
  have e3 : R * (N * r) ≤ R ^ 2 * (N * n) :=
    mul_le_mul hRR (mul_le_mul_of_nonneg_left hr hN) (by positivity) (by positivity)
  have e4 : R ^ 2 * (N * n) ≤ R ^ 4 * (N * n ^ 2) :=
    mul_le_mul hR24 (mul_le_mul_of_nonneg_left hn12 hN) (by positivity) hR4
  have e5 : R ^ 3 * (N * n ^ 2 + n ^ 3) ≤ R ^ 4 * (N * n ^ 2 + n ^ 3) := mul_le_mul_of_nonneg_right hR34 hS0
  have e6 : 150 * (R ^ 4 * (N * n ^ 2 + n ^ 3)) ≤ Cc * (R ^ 4 * (N * n ^ 2 + n ^ 3)) :=
    mul_le_mul_of_nonneg_right hCc (mul_nonneg hR4 hS0)
  have e7 : 0 ≤ R ^ 4 * (N * n ^ 2) := by positivity
  nlinarith [e1, e2, e3, e4, e5, e6, e7, h]
end Formalism.FourierDecayAlt.P.JCTx6.Link
