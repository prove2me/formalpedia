-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_antiextremized_pool
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:45:17.011837+00:00
-- url     : https://prove2.me/submissions/858070ba-f485-4e98-97da-7b8916e384fc

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace ExtLow

set_option maxHeartbeats 4000000 in
lemma ELQ1_box0 (x k : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (3/5:ℝ) ≤ k) (h4 : k ≤ (1:ℝ)) :
    0 ≤ -16*k^3*x^5 - 48*k^3*x^4 - 32*k^3*x^3 + 32*k^3*x^2 + 48*k^3*x + 16*k^3 - 12*k^2*x^6 - 11*k^2*x^5 + 91*k^2*x^4 + 114*k^2*x^3 + 106*k^2*x^2 - 23*k^2*x - 9*k^2 + 16*k*x^6 + 60*k*x^5 - 16*k*x^4 + 40*k*x^3 - 96*k*x^2 - 4*k*x - 12*x^5 + 36*x^4 - 36*x^3 + 12*x^2 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 27 * Y ^ (6:ℕ) * V ^ (3:ℕ) + 405 * Y ^ (6:ℕ) * U * V ^ (2:ℕ) + 1125 * Y ^ (6:ℕ) * U ^ (2:ℕ) * V + 875 * Y ^ (6:ℕ) * U ^ (3:ℕ) + 123 * X * Y ^ (5:ℕ) * V ^ (3:ℕ) + 3325 * X * Y ^ (5:ℕ) * U * V ^ (2:ℕ) + 9925 * X * Y ^ (5:ℕ) * U ^ (2:ℕ) * V + 7875 * X * Y ^ (5:ℕ) * U ^ (3:ℕ) + 144 * X ^ (2:ℕ) * Y ^ (4:ℕ) * V ^ (3:ℕ) + 13640 * X ^ (2:ℕ) * Y ^ (4:ℕ) * U * V ^ (2:ℕ) + 42400 * X ^ (2:ℕ) * Y ^ (4:ℕ) * U ^ (2:ℕ) * V + 33000 * X ^ (2:ℕ) * Y ^ (4:ℕ) * U ^ (3:ℕ) + 2652 * X ^ (3:ℕ) * Y ^ (3:ℕ) * V ^ (3:ℕ) + 44820 * X ^ (3:ℕ) * Y ^ (3:ℕ) * U * V ^ (2:ℕ) + 116500 * X ^ (3:ℕ) * Y ^ (3:ℕ) * U ^ (2:ℕ) * V + 81500 * X ^ (3:ℕ) * Y ^ (3:ℕ) * U ^ (3:ℕ) + 14016 * X ^ (4:ℕ) * Y ^ (2:ℕ) * V ^ (3:ℕ) + 100160 * X ^ (4:ℕ) * Y ^ (2:ℕ) * U * V ^ (2:ℕ) + 200000 * X ^ (4:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V + 120000 * X ^ (4:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) + 22272 * X ^ (5:ℕ) * Y * V ^ (3:ℕ) + 113920 * X ^ (5:ℕ) * Y * U * V ^ (2:ℕ) + 185600 * X ^ (5:ℕ) * Y * U ^ (2:ℕ) * V + 96000 * X ^ (5:ℕ) * Y * U ^ (3:ℕ) + 11520 * X ^ (6:ℕ) * V ^ (3:ℕ) + 49920 * X ^ (6:ℕ) * U * V ^ (2:ℕ) + 70400 * X ^ (6:ℕ) * U ^ (2:ℕ) * V + 32000 * X ^ (6:ℕ) * U ^ (3:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (x - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - x))
    (by linarith : (0:ℝ) ≤ (k - (3/5:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - k))
  have e : (8:ℝ) * (-16*k^3*x^5 - 48*k^3*x^4 - 32*k^3*x^3 + 32*k^3*x^2 + 48*k^3*x + 16*k^3 - 12*k^2*x^6 - 11*k^2*x^5 + 91*k^2*x^4 + 114*k^2*x^3 + 106*k^2*x^2 - 23*k^2*x - 9*k^2 + 16*k*x^6 + 60*k*x^5 - 16*k*x^4 + 40*k*x^3 - 96*k*x^2 - 4*k*x - 12*x^5 + 36*x^4 - 36*x^3 + 12*x^2) = 27 * ((1:ℝ) - x) ^ (6:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 405 * ((1:ℝ) - x) ^ (6:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 1125 * ((1:ℝ) - x) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 875 * ((1:ℝ) - x) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 123 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 3325 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 9925 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 7875 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 144 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 13640 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 42400 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 33000 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 2652 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 44820 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 116500 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 81500 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 14016 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 100160 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 200000 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 120000 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 22272 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * ((1:ℝ) - k) ^ (3:ℕ) + 113920 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 185600 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 96000 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * (k - (3/5:ℝ)) ^ (3:ℕ) + 11520 * (x - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 49920 * (x - (0:ℝ)) ^ (6:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 70400 * (x - (0:ℝ)) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 32000 * (x - (0:ℝ)) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 8)).1 hk

set_option maxHeartbeats 4000000 in
lemma ELQ1_all (x k : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (3/5:ℝ) ≤ k) (h4 : k ≤ (1:ℝ)) :
    0 ≤ -16*k^3*x^5 - 48*k^3*x^4 - 32*k^3*x^3 + 32*k^3*x^2 + 48*k^3*x + 16*k^3 - 12*k^2*x^6 - 11*k^2*x^5 + 91*k^2*x^4 + 114*k^2*x^3 + 106*k^2*x^2 - 23*k^2*x - 9*k^2 + 16*k*x^6 + 60*k*x^5 - 16*k*x^4 + 40*k*x^3 - 96*k*x^2 - 4*k*x - 12*x^5 + 36*x^4 - 36*x^3 + 12*x^2 := by
  exact ELQ1_box0 x k (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma ELQ2_box0 (x k : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (3/5:ℝ) ≤ k) (h4 : k ≤ (1:ℝ)) :
    0 ≤ 16*k^3*x^6 + 48*k^3*x^5 + 32*k^3*x^4 - 32*k^3*x^3 - 48*k^3*x^2 - 16*k^3*x - 9*k^2*x^6 - 23*k^2*x^5 + 106*k^2*x^4 + 114*k^2*x^3 + 91*k^2*x^2 - 11*k^2*x - 12*k^2 - 4*k*x^5 - 96*k*x^4 + 40*k*x^3 - 16*k*x^2 + 60*k*x + 16*k + 12*x^4 - 36*x^3 + 36*x^2 - 12*x := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 660 * Y ^ (6:ℕ) * V ^ (3:ℕ) + 2060 * Y ^ (6:ℕ) * U * V ^ (2:ℕ) + 1900 * Y ^ (6:ℕ) * U ^ (2:ℕ) * V + 500 * Y ^ (6:ℕ) * U ^ (3:ℕ) + 6033 * X * Y ^ (5:ℕ) * V ^ (3:ℕ) + 20055 * X * Y ^ (5:ℕ) * U * V ^ (2:ℕ) + 19775 * X * Y ^ (5:ℕ) * U ^ (2:ℕ) * V + 5625 * X * Y ^ (5:ℕ) * U ^ (3:ℕ) + 26364 * X ^ (2:ℕ) * Y ^ (4:ℕ) * V ^ (3:ℕ) + 89740 * X ^ (2:ℕ) * Y ^ (4:ℕ) * U * V ^ (2:ℕ) + 92900 * X ^ (2:ℕ) * Y ^ (4:ℕ) * U ^ (2:ℕ) * V + 28500 * X ^ (2:ℕ) * Y ^ (4:ℕ) * U ^ (3:ℕ) + 61092 * X ^ (3:ℕ) * Y ^ (3:ℕ) * V ^ (3:ℕ) + 215020 * X ^ (3:ℕ) * Y ^ (3:ℕ) * U * V ^ (2:ℕ) + 235500 * X ^ (3:ℕ) * Y ^ (3:ℕ) * U ^ (2:ℕ) * V + 78500 * X ^ (3:ℕ) * Y ^ (3:ℕ) * U ^ (3:ℕ) + 75456 * X ^ (4:ℕ) * Y ^ (2:ℕ) * V ^ (3:ℕ) + 279360 * X ^ (4:ℕ) * Y ^ (2:ℕ) * U * V ^ (2:ℕ) + 328000 * X ^ (4:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V + 120000 * X ^ (4:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) + 46848 * X ^ (5:ℕ) * Y * V ^ (3:ℕ) + 185600 * X ^ (5:ℕ) * Y * U * V ^ (2:ℕ) + 236800 * X ^ (5:ℕ) * Y * U ^ (2:ℕ) * V + 96000 * X ^ (5:ℕ) * Y * U ^ (3:ℕ) + 11520 * X ^ (6:ℕ) * V ^ (3:ℕ) + 49920 * X ^ (6:ℕ) * U * V ^ (2:ℕ) + 70400 * X ^ (6:ℕ) * U ^ (2:ℕ) * V + 32000 * X ^ (6:ℕ) * U ^ (3:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (x - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - x))
    (by linarith : (0:ℝ) ≤ (k - (3/5:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - k))
  have e : (8:ℝ) * (16*k^3*x^6 + 48*k^3*x^5 + 32*k^3*x^4 - 32*k^3*x^3 - 48*k^3*x^2 - 16*k^3*x - 9*k^2*x^6 - 23*k^2*x^5 + 106*k^2*x^4 + 114*k^2*x^3 + 91*k^2*x^2 - 11*k^2*x - 12*k^2 - 4*k*x^5 - 96*k*x^4 + 40*k*x^3 - 16*k*x^2 + 60*k*x + 16*k + 12*x^4 - 36*x^3 + 36*x^2 - 12*x) = 660 * ((1:ℝ) - x) ^ (6:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 2060 * ((1:ℝ) - x) ^ (6:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 1900 * ((1:ℝ) - x) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 500 * ((1:ℝ) - x) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 6033 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 20055 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 19775 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 5625 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (5:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 26364 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 89740 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 92900 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 28500 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (4:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 61092 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 215020 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 235500 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 78500 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) ^ (3:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 75456 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 279360 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 328000 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 120000 * (x - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) + 46848 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * ((1:ℝ) - k) ^ (3:ℕ) + 185600 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 236800 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 96000 * (x - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - x) * (k - (3/5:ℝ)) ^ (3:ℕ) + 11520 * (x - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - k) ^ (3:ℕ) + 49920 * (x - (0:ℝ)) ^ (6:ℕ) * (k - (3/5:ℝ)) * ((1:ℝ) - k) ^ (2:ℕ) + 70400 * (x - (0:ℝ)) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (2:ℕ) * ((1:ℝ) - k) + 32000 * (x - (0:ℝ)) ^ (6:ℕ) * (k - (3/5:ℝ)) ^ (3:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 8)).1 hk

set_option maxHeartbeats 4000000 in
lemma ELQ2_all (x k : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (3/5:ℝ) ≤ k) (h4 : k ≤ (1:ℝ)) :
    0 ≤ 16*k^3*x^6 + 48*k^3*x^5 + 32*k^3*x^4 - 32*k^3*x^3 - 48*k^3*x^2 - 16*k^3*x - 9*k^2*x^6 - 23*k^2*x^5 + 106*k^2*x^4 + 114*k^2*x^3 + 91*k^2*x^2 - 11*k^2*x - 12*k^2 - 4*k*x^5 - 96*k*x^4 + 40*k*x^3 - 16*k*x^2 + 60*k*x + 16*k + 12*x^4 - 36*x^3 + 36*x^2 - 12*x := by
  exact ELQ2_box0 x k (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma ELP_box0 (Y u : ℝ) (h1 : (-1/2:ℝ) ≤ Y) (h2 : Y ≤ (0:ℝ)) (h3 : (0:ℝ) ≤ u) (h4 : u ≤ (1/4:ℝ)) :
    0 ≤ 90*Y^4 + 30*Y^3 + 90*Y^2*u + 15*Y*u + 6*u^2 + 6/5 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 3936 * Y ^ (4:ℕ) * V ^ (2:ℕ) + 12672 * Y ^ (4:ℕ) * U * V + 9216 * Y ^ (4:ℕ) * U ^ (2:ℕ) + 1344 * X * Y ^ (3:ℕ) * V ^ (2:ℕ) + 9888 * X * Y ^ (3:ℕ) * U * V + 10464 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) + 9216 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (2:ℕ) + 18432 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V + 12096 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) + 6144 * X ^ (3:ℕ) * Y * V ^ (2:ℕ) + 9888 * X ^ (3:ℕ) * Y * U * V + 5664 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) + 1536 * X ^ (4:ℕ) * V ^ (2:ℕ) + 3072 * X ^ (4:ℕ) * U * V + 2016 * X ^ (4:ℕ) * U ^ (2:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (Y - (-1/2:ℝ))) (by linarith : (0:ℝ) ≤ ((0:ℝ) - Y))
    (by linarith : (0:ℝ) ≤ (u - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/4:ℝ) - u))
  have e : (5:ℝ) * (90*Y^4 + 30*Y^3 + 90*Y^2*u + 15*Y*u + 6*u^2 + 6/5) = 3936 * ((0:ℝ) - Y) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 12672 * ((0:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 9216 * ((0:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 1344 * (Y - (-1/2:ℝ)) * ((0:ℝ) - Y) ^ (3:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 9888 * (Y - (-1/2:ℝ)) * ((0:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 10464 * (Y - (-1/2:ℝ)) * ((0:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 9216 * (Y - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Y) ^ (2:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 18432 * (Y - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 12096 * (Y - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 6144 * (Y - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Y) * ((1/4:ℝ) - u) ^ (2:ℕ) + 9888 * (Y - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Y) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 5664 * (Y - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Y) * (u - (0:ℝ)) ^ (2:ℕ) + 1536 * (Y - (-1/2:ℝ)) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 3072 * (Y - (-1/2:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 2016 * (Y - (-1/2:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 5)).1 hk

set_option maxHeartbeats 4000000 in
lemma ELP_box1 (Y u : ℝ) (h1 : (0:ℝ) ≤ Y) (h2 : Y ≤ (1/2:ℝ)) (h3 : (0:ℝ) ≤ u) (h4 : u ≤ (1/4:ℝ)) :
    0 ≤ 90*Y^4 + 30*Y^3 + 90*Y^2*u + 15*Y*u + 6*u^2 + 6/5 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 1536 * Y ^ (4:ℕ) * V ^ (2:ℕ) + 3072 * Y ^ (4:ℕ) * U * V + 2016 * Y ^ (4:ℕ) * U ^ (2:ℕ) + 6144 * X * Y ^ (3:ℕ) * V ^ (2:ℕ) + 14688 * X * Y ^ (3:ℕ) * U * V + 10464 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) + 9216 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (2:ℕ) + 32832 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V + 26496 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) + 10944 * X ^ (3:ℕ) * Y * V ^ (2:ℕ) + 43488 * X ^ (3:ℕ) * Y * U * V + 34464 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) + 13536 * X ^ (4:ℕ) * V ^ (2:ℕ) + 36672 * X ^ (4:ℕ) * U * V + 23616 * X ^ (4:ℕ) * U ^ (2:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (Y - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/2:ℝ) - Y))
    (by linarith : (0:ℝ) ≤ (u - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/4:ℝ) - u))
  have e : (5:ℝ) * (90*Y^4 + 30*Y^3 + 90*Y^2*u + 15*Y*u + 6*u^2 + 6/5) = 1536 * ((1/2:ℝ) - Y) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 3072 * ((1/2:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 2016 * ((1/2:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 6144 * (Y - (0:ℝ)) * ((1/2:ℝ) - Y) ^ (3:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 14688 * (Y - (0:ℝ)) * ((1/2:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 10464 * (Y - (0:ℝ)) * ((1/2:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 9216 * (Y - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - Y) ^ (2:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 32832 * (Y - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 26496 * (Y - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 10944 * (Y - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - Y) * ((1/4:ℝ) - u) ^ (2:ℕ) + 43488 * (Y - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - Y) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 34464 * (Y - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - Y) * (u - (0:ℝ)) ^ (2:ℕ) + 13536 * (Y - (0:ℝ)) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 36672 * (Y - (0:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 23616 * (Y - (0:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 5)).1 hk

set_option maxHeartbeats 4000000 in
lemma ELP_all (Y u : ℝ) (h1 : (-1/2:ℝ) ≤ Y) (h2 : Y ≤ (1/2:ℝ)) (h3 : (0:ℝ) ≤ u) (h4 : u ≤ (1/4:ℝ)) :
    0 ≤ 90*Y^4 + 30*Y^3 + 90*Y^2*u + 15*Y*u + 6*u^2 + 6/5 := by
  rcases le_total Y (0:ℝ) with h1 | h1
  · exact ELP_box0 Y u (by linarith) (by linarith) (by linarith) (by linarith)
  · exact ELP_box1 Y u (by linarith) (by linarith) (by linarith) (by linarith)



/-- The odd quintic multiplier profile `ψ_k(y) = k y + 3 y^5`. -/
noncomputable def psi (k y : ℝ) : ℝ := k * y + 3 * y ^ 5

lemma psi_neg (k y : ℝ) : psi k (-y) = - psi k y := by unfold psi; ring

lemma coreI (x k r : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (k0 : 3/5 ≤ k) (k1 : k ≤ 1) (hr0 : 0 ≤ r)
    (hr : x ≤ r * (k + (1 - k) * x)) :
    (1 / (1 + r)) ^ 2 ≤ 1 / 4 + 2 * psi k (1 / (1 + x) - 1 / 2) * (1 / (1 + x)) := by
  have hL : 0 < k + (1 - k) * x := by nlinarith
  have hLx : 0 < k + (1 - k) * x + x := by linarith
  have h1x : 0 < 1 + x := by linarith
  have step1 : 1 / (1 + r) ≤ (k + (1 - k) * x) / (k + (1 - k) * x + x) := by
    rw [div_le_div_iff₀ (by linarith) hLx]; nlinarith
  have step2 := pow_le_pow_left₀ (by positivity) step1 2
  have hQ := ELQ1_all x k hx0.le hx1 k0 k1
  have e : 1 / 4 + 2 * psi k (1 / (1 + x) - 1 / 2) * (1 / (1 + x))
      - ((k + (1 - k) * x) / (k + (1 - k) * x + x)) ^ 2
      = (1 - x) ^ 2 * (-16*k^3*x^5 - 48*k^3*x^4 - 32*k^3*x^3 + 32*k^3*x^2 + 48*k^3*x + 16*k^3 - 12*k^2*x^6 - 11*k^2*x^5 + 91*k^2*x^4 + 114*k^2*x^3 + 106*k^2*x^2 - 23*k^2*x - 9*k^2 + 16*k*x^6 + 60*k*x^5 - 16*k*x^4 + 40*k*x^3 - 96*k*x^2 - 4*k*x - 12*x^5 + 36*x^4 - 36*x^3 + 12*x^2) / (16 * (1 + x) ^ 6 * (k + (1 - k) * x + x) ^ 2) := by
    have n1 := hLx.ne'; have n2 := h1x.ne'
    unfold psi
    generalize hD : k + (1 - k) * x + x = D at n1 ⊢
    field_simp
    subst hD
    ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (-16*k^3*x^5 - 48*k^3*x^4 - 32*k^3*x^3 + 32*k^3*x^2 + 48*k^3*x + 16*k^3 - 12*k^2*x^6 - 11*k^2*x^5 + 91*k^2*x^4 + 114*k^2*x^3 + 106*k^2*x^2 - 23*k^2*x - 9*k^2 + 16*k*x^6 + 60*k*x^5 - 16*k*x^4 + 40*k*x^3 - 96*k*x^2 - 4*k*x - 12*x^5 + 36*x^4 - 36*x^3 + 12*x^2) / (16 * (1 + x) ^ 6 * (k + (1 - k) * x + x) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hQ) (by positivity)
  linarith

lemma coreII (x k r : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (k0 : 3/5 ≤ k) (k1 : k ≤ 1) (hr0 : 0 ≤ r)
    (hr : r ≤ k * x + 1 - k) :
    (r / (1 + r)) ^ 2 ≤ 1 / 4 - 2 * psi k (1 / (1 + x) - 1 / 2) * (1 - 1 / (1 + x)) := by
  have hU0 : 0 ≤ k * x + 1 - k := by nlinarith
  have h1x : 0 < 1 + x := by linarith
  have step1 : r / (1 + r) ≤ (k * x + 1 - k) / (1 + (k * x + 1 - k)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have step2 := pow_le_pow_left₀ (by positivity) step1 2
  have hQ := ELQ2_all x k hx0.le hx1 k0 k1
  have e : 1 / 4 - 2 * psi k (1 / (1 + x) - 1 / 2) * (1 - 1 / (1 + x))
      - ((k * x + 1 - k) / (1 + (k * x + 1 - k))) ^ 2
      = (1 - x) ^ 2 * (16*k^3*x^6 + 48*k^3*x^5 + 32*k^3*x^4 - 32*k^3*x^3 - 48*k^3*x^2 - 16*k^3*x - 9*k^2*x^6 - 23*k^2*x^5 + 106*k^2*x^4 + 114*k^2*x^3 + 91*k^2*x^2 - 11*k^2*x - 12*k^2 - 4*k*x^5 - 96*k*x^4 + 40*k*x^3 - 16*k*x^2 + 60*k*x + 16*k + 12*x^4 - 36*x^3 + 36*x^2 - 12*x) / (16 * (1 + x) ^ 6 * (1 + (k * x + 1 - k)) ^ 2) := by
    have n1 : 1 + (k * x + 1 - k) ≠ 0 := by linarith
    have n2 := h1x.ne'
    unfold psi
    generalize hD : 1 + (k * x + 1 - k) = D at n1 ⊢
    field_simp
    subst hD
    ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (16*k^3*x^6 + 48*k^3*x^5 + 32*k^3*x^4 - 32*k^3*x^3 - 48*k^3*x^2 - 16*k^3*x - 9*k^2*x^6 - 23*k^2*x^5 + 106*k^2*x^4 + 114*k^2*x^3 + 91*k^2*x^2 - 11*k^2*x - 12*k^2 - 4*k*x^5 - 96*k*x^4 + 40*k*x^3 - 16*k*x^2 + 60*k*x + 16*k + 12*x^4 - 36*x^3 + 36*x^2 - 12*x) / (16 * (1 + x) ^ 6 * (1 + (k * x + 1 - k)) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hQ) (by positivity)
  linarith

lemma young_up (x k : ℝ) (hx : 0 < x) (k0 : 0 ≤ k) (k1 : k ≤ 1) : x ^ k ≤ k * x + 1 - k := by
  have h := Real.geom_mean_le_arith_mean2_weighted k0 (by linarith : (0:ℝ) ≤ 1 - k) hx.le
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

lemma young_lo (x k : ℝ) (hx : 0 < x) (k0 : 0 ≤ k) (k1 : k ≤ 1) :
    x ≤ x ^ k * (k + (1 - k) * x) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (by linarith : (0:ℝ) ≤ 1 - k) k0 hx.le
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  have e : x = x ^ k * x ^ (1 - k) := by
    rw [← Real.rpow_add hx, show k + (1 - k) = (1:ℝ) by ring, Real.rpow_one]
  calc x = x ^ k * x ^ (1 - k) := e
    _ ≤ x ^ k * (k + (1 - k) * x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx.le _)

/-- The extremized linear pool `t_k(A) = A^k / (A^k + (1-A)^k)`. -/
noncomputable def T (k A : ℝ) : ℝ := A ^ k / (A ^ k + (1 - A) ^ k)

lemma den_pos {k A : ℝ} (hk : 0 < k) (hA : A ∈ Set.Icc (0:ℝ) 1) : 0 < A ^ k + (1 - A) ^ k := by
  rcases eq_or_lt_of_le hA.1 with h | h
  · rw [← h, Real.zero_rpow hk.ne', sub_zero, Real.one_rpow]; norm_num
  · have := Real.rpow_pos_of_pos h k
    have := Real.rpow_nonneg (by linarith [hA.2] : (0:ℝ) ≤ 1 - A) k
    linarith

lemma T_mem {k A : ℝ} (hk : 0 < k) (hA : A ∈ Set.Icc (0:ℝ) 1) : T k A ∈ Set.Icc (0:ℝ) 1 := by
  have hd := den_pos hk hA
  have h1 := Real.rpow_nonneg hA.1 k
  have h2 := Real.rpow_nonneg (by linarith [hA.2] : (0:ℝ) ≤ 1 - A) k
  unfold T
  exact ⟨div_nonneg h1 hd.le, (div_le_one hd).2 (by linarith)⟩

lemma T_compl {k A : ℝ} (hk : 0 < k) (hA : A ∈ Set.Icc (0:ℝ) 1) : T k (1 - A) = 1 - T k A := by
  have hd := den_pos hk hA
  unfold T
  rw [show 1 - (1 - A) = A by ring, eq_sub_iff_add_eq, add_comm ((1 - A) ^ k) (A ^ k), ← add_div,
    add_comm ((1 - A) ^ k) (A ^ k), div_self hd.ne']

lemma T_half {k : ℝ} (hk : 0 < k) : T k (1/2) = 1/2 := by
  unfold T
  have : (0:ℝ) < (1/2:ℝ) ^ k := by positivity
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
  field_simp
  ring

lemma keyHi1 {k A : ℝ} (k0 : 3/5 ≤ k) (k1 : k ≤ 1) (hA1 : 1/2 ≤ A) (hA2 : A ≤ 1) :
    T k A ^ 2 ≤ 1 / 4 + 2 * psi k (A - 1 / 2) * A := by
  have hk : 0 < k := by linarith
  rcases eq_or_lt_of_le hA2 with h | h
  · rw [h]; unfold T psi
    rw [sub_self, Real.zero_rpow hk.ne', Real.one_rpow]; norm_num; nlinarith
  · have hA0 : 0 < A := by linarith
    set x := (1 - A) / A with hx
    have hx0 : 0 < x := div_pos (by linarith) hA0
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hA0]; linarith
    have hxA : 1 - A = x * A := by rw [hx]; field_simp
    have hAx : A = 1 / (1 + x) := by field_simp; linarith
    set r := x ^ k with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg hx0.le k
    have hu : 0 < A ^ k := Real.rpow_pos_of_pos hA0 k
    have hT : T k A = 1 / (1 + r) := by
      unfold T
      rw [hxA, Real.mul_rpow hx0.le hA0.le, ← hr]
      field_simp
    have hlow : x ≤ r * (k + (1 - k) * x) := young_lo x k hx0 hk.le k1
    have hc := coreI x k r hx0 hx1 k0 k1 hr0 hlow
    rw [hT]
    rw [hAx]
    exact hc

lemma keyHi2 {k A : ℝ} (k0 : 3/5 ≤ k) (k1 : k ≤ 1) (hA1 : 1/2 ≤ A) (hA2 : A ≤ 1) :
    (1 - T k A) ^ 2 ≤ 1 / 4 - 2 * psi k (A - 1 / 2) * (1 - A) := by
  have hk : 0 < k := by linarith
  rcases eq_or_lt_of_le hA2 with h | h
  · rw [h]; unfold T
    rw [sub_self, Real.zero_rpow hk.ne', Real.one_rpow]; norm_num
  · have hA0 : 0 < A := by linarith
    set x := (1 - A) / A with hx
    have hx0 : 0 < x := div_pos (by linarith) hA0
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hA0]; linarith
    have hxA : 1 - A = x * A := by rw [hx]; field_simp
    have hAx : A = 1 / (1 + x) := by field_simp; linarith
    set r := x ^ k with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg hx0.le k
    have hu : 0 < A ^ k := Real.rpow_pos_of_pos hA0 k
    have hT : 1 - T k A = r / (1 + r) := by
      unfold T
      rw [hxA, Real.mul_rpow hx0.le hA0.le, ← hr]
      field_simp
      ring
    have hup : r ≤ k * x + 1 - k := young_up x k hx0 hk.le k1
    have hc := coreII x k r hx0 hx1 k0 k1 hr0 hup
    rw [hT]
    rw [hAx]
    exact hc

lemma key {k A : ℝ} (k0 : 3/5 ≤ k) (k1 : k ≤ 1) (hA : A ∈ Set.Icc (0:ℝ) 1) :
    T k A ^ 2 ≤ 1 / 4 + 2 * psi k (A - 1 / 2) * A := by
  rcases le_total (1/2) A with h | h
  · exact keyHi1 k0 k1 h hA.2
  · have hB : 1 - A ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hA.2], by linarith [hA.1]⟩
    have k2 := keyHi2 k0 k1 (by linarith : 1/2 ≤ 1 - A) (by linarith [hA.1])
    have hc := T_compl (by linarith : (0:ℝ) < k) hB
    rw [show (1:ℝ) - (1 - A) = A by ring] at hc
    have e1 : psi k (1 - A - 1 / 2) = - psi k (A - 1 / 2) := by
      rw [show 1 - A - 1 / 2 = -(A - 1 / 2) by ring, psi_neg]
    rw [e1, show (1:ℝ) - (1 - A) = A by ring, ← hc] at k2
    linarith

noncomputable def phiL (k x : ℝ) : ℝ := - psi k (x - 1 / 2)

lemma phiL_compl (k x : ℝ) : phiL k (1 - x) = - phiL k x := by unfold phiL psi; ring

lemma q0gen {k a b : ℝ} (k0 : 3/5 ≤ k) (k1 : k ≤ 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    T k ((a + b) / 2) ^ 2 ≤ 1 / 4 - phiL k a * a - phiL k b * b := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have h := key k0 k1 (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Set.Icc (0:ℝ) 1)
  have hP := ELP_all ((a + b) / 2 - 1 / 2) (((a - b) / 2) ^ 2) (by linarith) (by linarith)
    (by positivity) (by nlinarith)
  have e : (- phiL k a * a - phiL k b * b) - 2 * psi k ((a + b) / 2 - 1 / 2) * ((a + b) / 2)
      = ((a - b) / 2) ^ 2 * ((90*((a + b) / 2 - 1 / 2)^4 + 30*((a + b) / 2 - 1 / 2)^3 + 90*((a + b) / 2 - 1 / 2)^2*(((a - b) / 2) ^ 2) + 15*((a + b) / 2 - 1 / 2)*(((a - b) / 2) ^ 2) + 6*(((a - b) / 2) ^ 2)^2 + 6/5) + (2 * k - 6 / 5)) := by
    unfold phiL psi; ring
  have hnn : 0 ≤ ((a - b) / 2) ^ 2 * ((90*((a + b) / 2 - 1 / 2)^4 + 30*((a + b) / 2 - 1 / 2)^3 + 90*((a + b) / 2 - 1 / 2)^2*(((a - b) / 2) ^ 2) + 15*((a + b) / 2 - 1 / 2)*(((a - b) / 2) ^ 2) + 6*(((a - b) / 2) ^ 2)^2 + 6/5) + (2 * k - 6 / 5)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg hP (by linarith))
  linarith

lemma minimax_of_eq (k : ℝ) (k0 : 3/5 ≤ k) (k1 : k ≤ 1) (f : ℝ → ℝ → ℝ)
    (hf : ∀ a b, f a b = T k ((a + b) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hk : 0 < k := by linarith
  have hmid : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, (a + b) / 2 ∈ Set.Icc (0:ℝ) 1 := by
    intro a ha b hb
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hagg : IsAggFn f := by
    intro a ha b hb
    rw [hf]
    exact T_mem hk (hmid a ha b hb)
  have hfe : Function.uncurry f = fun p : ℝ × ℝ => T k ((p.1 + p.2) / 2) := by
    funext p; exact hf p.1 p.2
  have hfm : Measurable (Function.uncurry f) := by
    rw [hfe]; unfold T; fun_prop
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f (phiL k) 1 hagg hfm
    (by unfold phiL psi; fun_prop) ?_ ?_) ?_
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    set y := x - 1 / 2 with hy
    have hy1 : |y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hy5 : |y ^ 5| ≤ 1 / 32 := by
      rw [abs_pow]
      calc |y| ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ (abs_nonneg y) hy1 5
        _ = 1 / 32 := by norm_num
    have e : phiL k x = -(k * y) - 3 * y ^ 5 := by unfold phiL psi; rw [hy]; ring
    rw [e, abs_le]
    have a1 := abs_le.1 hy1; have a5 := abs_le.1 hy5
    constructor <;> nlinarith
  · intro a ha b hb
    have ha' : 1 - a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : 1 - b ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [hf]
    constructor
    · exact q0gen k0 k1 ha hb
    · have h := q0gen k0 k1 ha' hb'
      rw [phiL_compl, phiL_compl, show (1 - a + (1 - b)) / 2 = 1 - (a + b) / 2 by ring,
        T_compl hk (hmid a ha b hb)] at h
      linarith
  · have e : f (1 / 2) (1 / 2) = 1 / 2 := by
      rw [hf, show ((1:ℝ) / 2 + 1 / 2) / 2 = 1 / 2 by norm_num]
      exact T_half hk
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

end ExtLow

/-- **Mildly anti-extremized linear pools.** The aggregator
`f(x₁,x₂) = A^k / (A^k + (1-A)^k)` with `A = (x₁+x₂)/2` is general-minimax for every
exponent `k ∈ [3/5, 1]`. -/
theorem RegGen_antiextremized_pool_aux :
    ∀ k : ℝ, 3/5 ≤ k → k ≤ 1 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) :=
  fun k k0 k1 => ExtLow.minimax_of_eq k k0 k1 _ (fun _ _ => rfl)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ k : ℝ, 3/5 ≤ k → k ≤ 1 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) :=
  RegGen_antiextremized_pool_aux.{u}
