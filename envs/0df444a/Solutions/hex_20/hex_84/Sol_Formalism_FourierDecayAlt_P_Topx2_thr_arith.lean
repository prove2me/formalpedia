-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx2.thr_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:37.924121+00:00
-- url     : https://prove2.me/submissions/48f8aeb7-d4fc-4e72-8f88-23334120c7d8

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_1e.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishingAtRelevantPoints
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_5f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetClassEstimate
import Definitions.hex_e5.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreExpansionZeroFails
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Topx2
theorem _root_.solution {c₃ CV R Nn : ℝ} (hc₃ : 0 ≤ c₃) (hCV : 8 * c₃ ≤ CV) (hR : 1 ≤ R) (hN : 1 ≤ Nn) :
    c₃ * (R + 1) ^ 2 * (R * Nn + 1) ≤ R * (CV * (R ^ 3 * Nn + Nn ^ 2 + R ^ 4)) := by
  have hR0 : 0 ≤ R := by linarith
  have hN0 : 0 ≤ Nn := by linarith
  have hRN : 1 ≤ R * Nn := by nlinarith
  have h1 : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * R + 1) (sub_nonneg.2 hR)]
  have h2 : R * Nn + 1 ≤ 2 * (R * Nn) := by linarith
  have h3 : c₃ * (R + 1) ^ 2 * (R * Nn + 1) ≤ c₃ * (4 * R ^ 2) * (2 * (R * Nn)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hc₃) h2 (by linarith) (mul_nonneg hc₃ (by positivity))
  have hpos : 0 ≤ R ^ 3 * Nn + Nn ^ 2 + R ^ 4 := by positivity
  have h4 : 8 * c₃ * (R ^ 3 * Nn + Nn ^ 2 + R ^ 4) ≤ CV * (R ^ 3 * Nn + Nn ^ 2 + R ^ 4) :=
    mul_le_mul_of_nonneg_right hCV hpos
  have h5 : c₃ * (4 * R ^ 2) * (2 * (R * Nn)) ≤ R * (8 * c₃ * (R ^ 3 * Nn + Nn ^ 2 + R ^ 4)) := by
    nlinarith [mul_nonneg (mul_nonneg hc₃ (pow_nonneg hR0 3)) (mul_nonneg hN0 (sub_nonneg.2 hR)),
      mul_nonneg hc₃ (mul_nonneg hR0 (sq_nonneg Nn)), mul_nonneg hc₃ (pow_nonneg hR0 5)]
  calc c₃ * (R + 1) ^ 2 * (R * Nn + 1) ≤ c₃ * (4 * R ^ 2) * (2 * (R * Nn)) := h3
    _ ≤ R * (8 * c₃ * (R ^ 3 * Nn + Nn ^ 2 + R ^ 4)) := h5
    _ ≤ R * (CV * (R ^ 3 * Nn + Nn ^ 2 + R ^ 4)) := mul_le_mul_of_nonneg_left h4 hR0
end Formalism.FourierDecayAlt.P.Topx2
