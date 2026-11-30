-- Prove2me | solution 1 for GlobalTheory.iterate_pderiv_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:14.908554+00:00
-- url     : https://prove2.me/submissions/846152bc-72e8-478c-a5d3-a924a59aeeeb

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {σ ι : Type*} (i : σ) (n : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (pderiv i)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (pderiv i)^[n] (f a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]
end GlobalTheory
