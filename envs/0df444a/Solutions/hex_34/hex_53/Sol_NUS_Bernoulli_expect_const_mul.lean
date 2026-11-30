-- Prove2me | solution 1 for NUS.Bernoulli.expect_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:34:29.239204+00:00
-- url     : https://prove2.me/submissions/8ceaa01a-8521-41b2-b39b-810df5350fad

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ c : ℝ) (F : (ι → Bool) → ℝ) :
    expect θ (fun ω => c * F ω) = c * expect θ F := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring
end NUS.Bernoulli
