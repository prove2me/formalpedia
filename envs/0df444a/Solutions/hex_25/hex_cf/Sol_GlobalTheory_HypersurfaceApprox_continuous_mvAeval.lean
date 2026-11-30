-- Prove2me | solution 1 for GlobalTheory.HypersurfaceApprox.continuous_mvAeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:25:21.562231+00:00
-- url     : https://prove2.me/submissions/5a833039-c4af-4704-8673-c5e714fb4ce0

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
namespace GlobalTheory.HypersurfaceApprox
theorem _root_.solution {K : Type*} [CommRing K] {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Algebra K R] {d : ℕ} (c : MvPolynomial (Fin d) K) :
    Continuous (fun y : Fin d → R => MvPolynomial.aeval y c) := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f n hf => simp only [map_mul, MvPolynomial.aeval_X]; exact hf.mul (continuous_apply n)
end GlobalTheory.HypersurfaceApprox
