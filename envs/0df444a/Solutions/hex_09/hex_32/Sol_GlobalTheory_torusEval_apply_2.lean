-- Prove2me | solution 2 for GlobalTheory.torusEval_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:34.324614+00:00
-- url     : https://prove2.me/submissions/b589905b-4954-4026-98ac-c73e338cb74f

import Mathlib
import Definitions.hex_4c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteOfIsClosedTorusZariskiOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology
open GlobalTheory
open AddMonoidAlgebra
variable {R : Type*} [CommRing R] {X : Type*} [AddCommGroup X]
theorem solution (t : Multiplicative X →* Rˣ) (f : AddMonoidAlgebra R X) :
    torusEval t f = f.coeff.sum fun x a => a * t (Multiplicative.ofAdd x) := by 
  rfl
