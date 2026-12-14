-- Prove2me | solution 3 for GlobalTheory.HypersurfaceApprox.continuous_mvAeval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:59:43.749194+00:00
-- url     : https://prove2.me/submissions/43efa3b0-874d-4b43-a8b7-26be0f1b21db

import Mathlib
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Topology
open GlobalTheory GlobalTheory.HypersurfaceApprox
theorem solution {K : Type*} [CommRing K] {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Algebra K R] {d : ℕ} (c : MvPolynomial (Fin d) K) :
    Continuous (fun y : Fin d → R => MvPolynomial.aeval y c) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MvPolynomial.aeval; first | fun_prop | continuity | measurability | simp_all | aesop)
