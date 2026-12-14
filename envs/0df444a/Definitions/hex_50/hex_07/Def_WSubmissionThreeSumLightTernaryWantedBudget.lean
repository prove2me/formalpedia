-- Prove2me | Definitions.hex_50.hex_07.Def_WSubmissionThreeSumLightTernaryWantedBudget
-- name    : WSubmissionThreeSumLightTernaryWantedBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:50:21.352847+00:00
-- url     : https://prove2.me/theorems/50074fb6-6af6-581c-a63a-2976cdcd8508
-- title:
--   W module Submission.ThreeSum.LightTernaryWantedBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_3a.hex_eb.Def_WSubmissionThreeSumLightTernaryWantedCanonical
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
namespace ThreeSum.LightTernaryWantedBudget
open LightTernaryWantedCanonical

/-- Arithmetic cost depends on the bit length of the signed target. -/
theorem node_budget (P V W : ℕ) (hV : V ≤ 2^W) :
    overhead P V+stepCost V+40 ≤ 1000*(P+W+3) := by
  have hp : 1 ≤ 2^W := one_le_pow₀ (by omega : 1 ≤ (2 : ℕ))
  have hbound : 2*V+1 ≤ 2^(W+2) := by rw [pow_add]; norm_num; omega
  have hlog := Nat.log_mono_right (b := 2) hbound
  rw [Nat.log_pow (by norm_num : 1 < (2 : ℕ))] at hlog
  unfold overhead stepCost LightResidues.residueBudget LightTernaryDivide.time LightOutputDecodeDivide.budget
  omega

/-- With a fixed native radix and exponentially bounded target magnitude,
the actual DFS spends only a quadratic polynomial in block count per fiber. -/
theorem time_polynomial (P C V A J : ℕ) (hC : 1 ≤ C)
    (hV : V ≤ A*(P+1)^J) :
    time P C V J ≤ 1000*(A+2*P+4)*(J+1)^2*C^J := by
  have hA : A ≤ 2^A := (Nat.lt_two_pow_self).le
  have hP : P+1 ≤ 2^(P+1) := (Nat.lt_two_pow_self).le
  have hp : (P+1)^J ≤ (2^(P+1))^J := Nat.pow_le_pow_left hP J
  have hv : V ≤ 2^(A+(P+1)*J) := by
    calc
      V ≤ A*(P+1)^J := hV
      _ ≤ 2^A*(2^(P+1))^J := Nat.mul_le_mul hA hp
      _ = _ := by rw [← pow_mul,← pow_add]
  have hn := node_budget P V (A+(P+1)*J) hv
  have hl : P+(A+(P+1)*J)+3 ≤ (A+2*P+4)*(J+1) := by nlinarith
  have hlin : overhead P V+stepCost V+40 ≤ 1000*(A+2*P+4)*(J+1) := by
    calc
      _ ≤ 1000*(P+(A+(P+1)*J)+3) := hn
      _ ≤ 1000*((A+2*P+4)*(J+1)) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  calc
    time P C V J ≤ (overhead P V+stepCost V+40)*(J+1)*C^J := time_bound P C V hC J
    _ ≤ (1000*(A+2*P+4)*(J+1))*(J+1)*C^J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
    _ = _ := by ring
end ThreeSum.LightTernaryWantedBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


