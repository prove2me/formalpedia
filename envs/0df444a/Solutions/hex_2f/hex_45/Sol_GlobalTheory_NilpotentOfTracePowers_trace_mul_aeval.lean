-- Prove2me | solution 1 for GlobalTheory.NilpotentOfTracePowers.trace_mul_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:03.412506+00:00
-- url     : https://prove2.me/submissions/be756113-d81c-49ca-b0b7-a68ddfafe912

import Mathlib
import Definitions.hex_f4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNilpotentOfTracePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NilpotentOfTracePowers
namespace GlobalTheory.NilpotentOfTracePowers
theorem _root_.solution {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (h : ∀ k : ℕ, 1 ≤ k → LinearMap.trace K V (f ^ k) = 0) (p : K[X]) :
    LinearMap.trace K V (f * aeval f p) = 0 := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_smul_comm, map_smul, ← pow_succ', h (i + 1) (by omega), smul_zero]
end GlobalTheory.NilpotentOfTracePowers
