-- Prove2me | solution 3 for GlobalTheory.torusEval_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:31.315812+00:00
-- url     : https://prove2.me/submissions/408ad8b0-d637-4c99-99ab-5b53a25ea8d5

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
  | (try unfold torusEval; try unfold f.coeff.sum; try unfold Multiplicative.ofAdd; first | rfl | simp_all | ring | omega | grind | aesop)
