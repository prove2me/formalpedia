-- Prove2me | solution 1 for GlobalTheory.T.amplitudeMultOneDecay_of_largeGapHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:21:25.104952+00:00
-- url     : https://prove2.me/submissions/28392d8f-9817-4fb6-a795-d285b4805aab

import Mathlib
import Definitions.hex_f5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypotheses
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypothesesStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_f5.hex_d3.Thm_GlobalTheory_Amp_LocalInputsGap_locIn_of_hypGap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.GapIn.Hyp → ∀ Cg cb Cu cT CT C0 : ℝ, ∃ m₀ : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl : ℝ), Big D large₂ Cl m₀ → LocIn D large₂ C' Cl Cg cb Cu cT CT C0 := by
  first | exact @GlobalTheory.Amp.LocalInputsGap.locIn_of_hypGap | exact GlobalTheory.Amp.LocalInputsGap.locIn_of_hypGap | (intros; apply GlobalTheory.Amp.LocalInputsGap.locIn_of_hypGap <;> assumption)
end _root_.GlobalTheory.T
