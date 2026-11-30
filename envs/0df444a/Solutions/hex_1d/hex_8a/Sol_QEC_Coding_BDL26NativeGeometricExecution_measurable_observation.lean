-- Prove2me | solution 1 for QEC.Coding.BDL26NativeGeometricExecution.measurable_observation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T12:06:08.168278+00:00
-- url     : https://prove2.me/submissions/919b0e50-f620-4d93-9ed6-794c4d4dc3f2

import Definitions.hex_23.hex_bc.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeKeyExecutionBridge
import Definitions.hex_97.hex_91.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricExecution
import Theorems.hex_5b.hex_45.Thm_QEC_Coding_BDL26NativeGeometricExecution_observation_decoded
import Theorems.hex_b9.hex_cc.Thm_QEC_Coding_BDL26KeyedGeometric_measurableSet_keyBad
import Theorems.hex_48.hex_24.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_measurable_decodeTable
import Theorems.hex_4e.hex_46.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_measurable_jointObservation


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26NativeGeometricExecution
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26BoundedValence
open BDL26ReplacementEmbedding BDL26TannerLocalRegularity
open BDL26RandomPerturbation BDL26KeyedGeometric BDL26KeyedGeometricExecution
open BDL26NativeKeyExecutionBridge
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
open scoped Classical BigOperators ENNReal
namespace QEC.Coding.BDL26NativeGeometricExecution
theorem _root_.solution (S : OddScale) (n : ℕ)
    (J : Vertex (Presentation S n) → Space) {r : ℝ} (hr : 0 ≤ r)
    (lambda : ℝ) (K : ℕ) : Measurable (observation S n J hr lambda K) := by
  have he : observation S n J hr lambda K =
      Resampling.VariableRelabeling.jointObservation (U S n J r) (B S n J r lambda K) ∘
        decodedTable S n := funext (observation_decoded S n J hr lambda K)
  have hd : Measurable (decodedTable S n) :=
    Resampling.VariableRelabeling.measurable_decodeTable (SR.decode S n)
  rw [he]
  exact (Resampling.VariableRelabeling.measurable_jointObservation _ _
    (measurableSet_keyBad _ _ _ _ _ _ _)).comp hd
end QEC.Coding.BDL26NativeGeometricExecution
