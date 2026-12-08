-- Prove2me | solution 3 for QEC.Coding.BDL26ReplacementMaterialization.starCode_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:43:17.945333+00:00
-- url     : https://prove2.me/submissions/8158e38b-b482-4ef7-9d7e-3f465ed78369

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ReplacementMaterialization
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RXLocalReplacement BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26RandomPhysicalLocality BDL26BoundedValence BDL26TannerLocalRegularity
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
theorem solution (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → Space) (x : P.X) (v : XStarVertex P x) :
    (starCode P S x v).eval J = starVertexPoint P S J x v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold starCode; try unfold eval; try unfold starVertexPoint; first | rfl | ring | abel | norm_num | simp_all | grind)
