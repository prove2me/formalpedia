-- Prove2me | solution 1 for QEC.Coding.BDL26PaidRowsComposition.streamTotalCost_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:07:45.571604+00:00
-- url     : https://prove2.me/submissions/8e729138-260d-4f6c-8af7-0cbd67348456

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Theorems.hex_cf.hex_e5.Thm_QEC_Coding_BDL26PaidRowsComposition_totalCost_integral_le
import Theorems.hex_ae.hex_fe.Thm_QEC_Coding_BDL26PaidRowsComposition_streamTotalCost_integral_eq

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PaidRowsComposition
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26ReplacementMaterialization BDL26IncomingRowsExecution
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
namespace QEC.Coding.BDL26PaidRowsComposition
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) (N : ℕ) :
    (∫⁻ omega, streamTotalCost p N omega ∂BDL26CountableEmbeddingExperiment.streamLaw p) ≤
      (((391*operationConstant ((6*p.m+2)*p.lambda)*65^10+65536*65^2+195)*
        (stageQubits p N+1)^12 : ℕ) : ℝ≥0∞) := by
  rw [streamTotalCost_integral_eq]
  exact totalCost_integral_le p N
end QEC.Coding.BDL26PaidRowsComposition
