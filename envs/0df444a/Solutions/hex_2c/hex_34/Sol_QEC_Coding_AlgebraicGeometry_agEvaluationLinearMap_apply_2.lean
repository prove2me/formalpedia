-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.agEvaluationLinearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:18.179993+00:00
-- url     : https://prove2.me/submissions/26de859f-b1bb-445f-8709-fd2d63832ca8

import Mathlib
import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_c1.hex_dd.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_NegativeDegreeVanishing
import Definitions.hex_01.hex_af.Def_QEC_Coding_AlgebraicGeometry_Places_RationalPlaceDegree
import Definitions.hex_eb.hex_1e.Def_QEC_Coding_AlgebraicGeometry_Codes_Evaluation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped BigOperators Polynomial RatFunc WithZero
variable {k F ι : Type*}
variable [Field k] [Finite k] [Field F] [Algebra k F]
variable [Fintype ι]
theorem solution (G : Divisor (GlobalPlace k F))
    (Q : ι → RationalPlace k F) (hG : ∀ i, G (Q i).place = 0)
    (f : GlobalPlace.riemannRochSubmodule G) (i : ι) :
    agEvaluationLinearMap G Q hG f i =
      (Q i).evaluateRegular (f : F) (evaluationRegularity G Q hG f i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold evaluationRegularity; first | rfl | simp_all | ring | omega | grind | aesop)
