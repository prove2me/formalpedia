-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.ok_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:49:04.948288+00:00
-- url     : https://prove2.me/submissions/f854b80c-3d1b-4f4f-b640-484ca633c115

import Definitions.hex_e2.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
import Theorems.hex_8f.hex_78.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_zero
import Theorems.hex_a6.hex_12.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_int_zero
import Theorems.hex_1a.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_good_zero
import Theorems.hex_21.hex_a0.Thm_Formalism_FourierDecayAlt_P_Qx2_good_zero
import Theorems.hex_c6.hex_e2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_zero
import Theorems.hex_e2.hex_d8.Thm_Formalism_FourierDecayAlt_P_Qx6_int_zero
import Theorems.hex_7b.hex_59.Thm_Formalism_FourierDecayAlt_P_S3x8_int_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
variable {μ ℓ}
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution : OK μ ℓ (0 : Module.End ℂ (V1 E)) := fun _ _ _ _ => ⟨good_zero, int_zero⟩
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
