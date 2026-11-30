-- Prove2me | solution 1 for QEC.Coding.BDL26RandomPerturbation.VariableRelabeling.original_totalCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T01:49:29.472709+00:00
-- url     : https://prove2.me/submissions/f9541d99-7323-443c-8340-e700d0b27a06

import Definitions.hex_50.hex_96.Def_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling
import Definitions.hex_fc.hex_e7.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_Execution
import Definitions.hex_06.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_DecodingGraph
import Definitions.hex_48.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_VariableRelabeling
import Theorems.hex_83.hex_61.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_totalCount_conjugacy


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation QEC.Coding.BDL26RandomPerturbation.VariableRelabeling
open BDL26FiniteTannerSquare BDL26ReplacementEmbedding BDL26DecodingGraph
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
open QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling
variable {A : Type*} [Fintype A] [DecidableEq A]
namespace QEC.Coding.BDL26RandomPerturbation.VariableRelabeling
theorem _root_.solution (P : TannerSquarePresentation) (J : Vertex P → Space)
    (r lambda : ℝ) (K : ℕ) (u : A ≃ Vertex P) (T : HTable (Vertex P) Space) (e : Event P J r) :
    totalCount (pulledSupport P J r u) (pulledBad P J r lambda K u) (encodeTable u T) e=
      totalCount (eventSupport P J r) (eventBad P J r lambda K) T e :=
  totalCount_conjugacy u _ _ T e
end QEC.Coding.BDL26RandomPerturbation.VariableRelabeling
