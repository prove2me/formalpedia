-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_nnreal_mul_ofReal_le_551834fd715b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:39.024894+00:00
-- url     : https://prove2.me/submissions/5699bf21-662b-45c1-bfd4-f65a86c88a7c

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Measure
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
theorem _root_.solution (c : NNReal) (C η α : ℝ) :
    (c : ENNReal) * ENNReal.ofReal (C * η ^ α) ≤ ENNReal.ofReal (((c : ℝ) + 1) * C * η ^ α) := by
  have h1 : (c : ENNReal) ≤ ENNReal.ofReal ((c : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [mul_assoc, ENNReal.ofReal_mul (p := (c : ℝ) + 1) (by positivity)]
  exact mul_le_mul_of_nonneg_right h1 (zero_le)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
