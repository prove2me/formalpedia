-- Prove2me | solution 1 for GlobalTheory.SimNormSq.commute_aeval_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:28.697731+00:00
-- url     : https://prove2.me/submissions/eeda29b2-63cd-4e0b-878a-17c3e7c0eb25

import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalEqZeroOfSqEqZeroOfPosDefSimilitude
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
open GlobalTheory GlobalTheory.SimNormSq
open Polynomial
namespace GlobalTheory.SimNormSq
theorem _root_.solution {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {x y : A} (h : Commute y x) (p : R[X]) : Commute y (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n a =>
    rw [aeval_monomial]; exact (Algebra.commute_algebraMap_right a y).mul_right (h.pow_right n)
end GlobalTheory.SimNormSq
