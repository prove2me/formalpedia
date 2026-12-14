-- Prove2me | Definitions.hex_8f.hex_ad.Def_WSubmissionThreeSumTernaryPairedInitialBudget
-- name    : WSubmissionThreeSumTernaryPairedInitialBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:19:27.653496+00:00
-- url     : https://prove2.me/theorems/8fad8291-bb00-5f16-8f6d-d1d4131d2089
-- title:
--   W module Submission.ThreeSum.TernaryPairedInitialBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_8c.hex_1b.Def_WSubmissionThreeSumTernaryPairedInitial
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.TernaryPairedInitialBudget

/-- An explicitly computable upper budget: no initial minor is evaluated. -/
def upper (K Λ b n carries : ℕ) : ℕ :=
  n^(2*K+1)*carries*Λ^(2*K)*((2*K).factorial*b^(2*K))^2

theorem fourth_bound (K Λ b n carries C : ℕ)
    (hcarry : carries^4*Λ^(8*K)≤C*n) :
    (upper K Λ b n carries)^4≤
      (C*((2*K).factorial*b^(2*K))^8)*n^(8*K+5) := by
  have h := Nat.mul_le_mul_left (n^(8*K+4)*((2*K).factorial*b^(2*K))^8) hcarry
  calc
    _ = (n^(8*K+4)*((2*K).factorial*b^(2*K))^8)*(carries^4*Λ^(8*K)) := by
      unfold upper
      simp only [mul_pow,←pow_mul]
      have h1 : (2*K+1)*4=8*K+4 := by omega
      have h2 : 2*K*4=8*K := by omega
      rw [h1,h2]
      ring
    _ ≤ _ := h
    _ = _ := by
      rw [show 8*K+5=(8*K+4)+1 by omega,pow_succ]
      ring


theorem target_count_le (K Λ b n carries targets : ℕ) (ht : targets≤n*carries) :
    targets*n^(2*K)*Λ^(2*K)*((2*K).factorial*b^(2*K))^2≤upper K Λ b n carries := by
  unfold upper
  calc
    _ ≤ (n*carries)*n^(2*K)*Λ^(2*K)*((2*K).factorial*b^(2*K))^2 := by
      gcongr
    _ = _ := by rw [pow_succ]; ring

theorem target_count_fourth_bound (K Λ b n carries targets C : ℕ)
    (ht : targets≤n*carries) (hcarry : carries^4*Λ^(8*K)≤C*n) :
    (targets*n^(2*K)*Λ^(2*K)*((2*K).factorial*b^(2*K))^2)^4≤
      (C*((2*K).factorial*b^(2*K))^8)*n^(8*K+5) :=
  (Nat.pow_le_pow_left (target_count_le K Λ b n carries targets ht) 4).trans
    (fourth_bound K Λ b n carries C hcarry)

end ThreeSum.TernaryPairedInitialBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


