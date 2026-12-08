-- Prove2me | solution 3 for QEC.Coding.BDL26KeyedGeometric.legacy_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:11:47.759135+00:00
-- url     : https://prove2.me/submissions/ff0e79f6-a07e-4ccc-b09f-17c536adf353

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
  | (try unfold KeyAvoid; try unfold triangleKey; try unfold triangleKey_injective; first | rfl | ring | abel | norm_num | simp_all | grind)
