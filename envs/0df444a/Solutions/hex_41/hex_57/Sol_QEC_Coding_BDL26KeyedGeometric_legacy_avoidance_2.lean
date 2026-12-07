-- Prove2me | solution 2 for QEC.Coding.BDL26KeyedGeometric.legacy_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:32:34.603664+00:00
-- url     : https://prove2.me/submissions/345b0b3e-0629-40ed-8380-922480c631e6

import Definitions.hex_08.hex_f3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricAvoidance
import Definitions.hex_d2.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricLegacy
import Theorems.hex_1c.hex_0c.Thm_QEC_Coding_BDL26RandomPerturbation_triangleKey_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26KeyedGeometric
open BDL26FiniteTannerSquare BDL26BoundedValence BDL26ReplacementEmbedding
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory
theorem solution (P : TannerSquarePresentation) (J : Vertex P → Space)
    {L : ℝ} (p : GeometricParameters L) :
    KeyAvoid P (triangleKey P) (triangleKey_injective P) J p = geometricAvoidance P J p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
