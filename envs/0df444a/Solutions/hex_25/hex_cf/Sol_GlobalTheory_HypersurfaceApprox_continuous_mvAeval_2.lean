-- Prove2me | solution 2 for GlobalTheory.HypersurfaceApprox.continuous_mvAeval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:01:21.655579+00:00
-- url     : https://prove2.me/submissions/2a201ae8-22f0-443c-9e4b-29194e924e24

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
