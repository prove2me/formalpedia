-- Prove2me | solution 2 for QEC.Coding.BDL26CountableEmbeddingExperiment.streamStageCost_original
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:57:05.232784+00:00
-- url     : https://prove2.me/submissions/b1ed312b-8454-45a7-8d47-701c9ec14efc

import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CountableEmbeddingExperiment
open Classical MeasureTheory
open BDL26FiniteEmbeddingExperiment BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RandomPerturbation BDL26ReplacementEmbedding
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
theorem solution {L : ℝ} (p : GeometricParameters L) (i : ℕ)
    (omega : Omega p) :
    streamStageCost p i omega = actualExecutionCost (StagePresentation p i)
      (levelMap p omega i) (by positivity : (0 : ℝ) ≤ anchorRadius p.m)
      p.lambda ((6*p.m+2)*p.lambda) (omega i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
