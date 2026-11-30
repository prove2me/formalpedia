-- Prove2me | solution 1 for NUS.Bernoulli.exists_expect_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:30:39.883802+00:00
-- url     : https://prove2.me/submissions/ba1899f4-51f6-4411-971d-4ef0b071b1e6

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_80.hex_3f.Thm_NUS_Bernoulli_wt_pos
import Theorems.hex_48.hex_9e.Thm_NUS_Bernoulli_expect_const

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (F : (ι → Bool) → ℝ) :
    ∃ ω : ι → Bool, expect θ F ≤ F ω := by
  by_contra h
  push Not at h
  have h1 : expect θ F < expect θ F := by
    conv_rhs => rw [← expect_const θ (expect θ F) (ι := ι)]
    unfold expect
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ =>
      mul_lt_mul_of_pos_left (h ω) (wt_pos hθ0 hθ1 ω)
  exact lt_irrefl _ h1
end NUS.Bernoulli
