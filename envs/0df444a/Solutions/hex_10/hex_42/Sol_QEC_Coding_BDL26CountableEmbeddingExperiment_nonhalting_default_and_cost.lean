-- Prove2me | solution 1 for QEC.Coding.BDL26CountableEmbeddingExperiment.nonhalting_default_and_cost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T01:36:15.829024+00:00
-- url     : https://prove2.me/submissions/a8e92723-c6b0-4ec0-aff4-a08743cf82c7

import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Theorems.hex_9e.hex_2e.Thm_QEC_Coding_BDL26CountableEmbeddingExperiment_streamStageCost_nonhalting
import Theorems.hex_02.hex_7b.Thm_QEC_Coding_BDL26CountableEmbeddingExperiment_streamHaltTime_of_not_halts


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
namespace QEC.Coding.BDL26CountableEmbeddingExperiment
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) (i : ℕ)
    (omega : Omega p) (h : ¬ streamHalts p i omega) :
    streamHaltTime p i omega = 0 ∧ streamStageCost p i omega = ∞ :=
  ⟨streamHaltTime_of_not_halts p i omega h, streamStageCost_nonhalting p i omega h⟩
end QEC.Coding.BDL26CountableEmbeddingExperiment
