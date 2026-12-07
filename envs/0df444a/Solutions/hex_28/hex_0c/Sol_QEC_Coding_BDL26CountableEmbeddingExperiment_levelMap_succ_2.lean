-- Prove2me | solution 2 for QEC.Coding.BDL26CountableEmbeddingExperiment.levelMap_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:50.464104+00:00
-- url     : https://prove2.me/submissions/09d55678-974d-4db2-aa5c-529306492bdf

import Definitions.hex_8b.hex_e5.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperiment_Core
import Mathlib.Probability.Independence.InfinitePi
import Definitions.hex_77.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperiment
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CountableEmbeddingExperiment
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteEmbeddingExperiment BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal ProbabilityTheory BigOperators
theorem solution {L : ℝ} (p : GeometricParameters L) (omega : Omega p) (n : ℕ) :
    levelMap p omega (n+1) = physicalSuccessorOutput p n (levelMap p omega n) (omega n) := by 
  rfl
