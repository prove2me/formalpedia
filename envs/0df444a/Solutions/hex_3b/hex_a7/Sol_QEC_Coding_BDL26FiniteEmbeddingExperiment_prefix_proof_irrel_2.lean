-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteEmbeddingExperiment.prefix_proof_irrel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:12:29.80662+00:00
-- url     : https://prove2.me/submissions/7fb76a48-ee00-43e7-ac0f-0ec815b897da

import Definitions.hex_3a.hex_cb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_EmbeddingKernel
import Definitions.hex_45.hex_c4.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SeedEmbedding
import Definitions.hex_b0.hex_54.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperiment_Core
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FiniteEmbeddingExperiment
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
theorem solution {L : ℝ} (p : GeometricParameters L) (m n : ℕ)
    (h h' : m ≤ n) : experimentPrefix p m n h = experimentPrefix p m n h' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
