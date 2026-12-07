-- Prove2me | solution 2 for QEC.Coding.BDL26ReplacementMaterialization.starCode_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:59.020193+00:00
-- url     : https://prove2.me/submissions/296b694e-3fe7-46d7-be65-08f85ee7ff63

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
