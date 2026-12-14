-- Prove2me | Definitions.hex_51.hex_b9.Def_WSubmissionThreeSumBoxBounds
-- name    : WSubmissionThreeSumBoxBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:41:32.210241+00:00
-- url     : https://prove2.me/theorems/51b91374-f7ba-5b96-ae21-128927eacc90
-- title:
--   W module Submission.ThreeSum.BoxBounds
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0a.hex_2f.Def_WSubmissionThreeSumBoxStages
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Derived integer bounds for signed sparse-box sums -/

namespace ThreeSum.BoxBounds

open Finset ThreeSum.SubsetAddress

theorem boxSum_abs_le {L cut U : ℕ} (flags free : Finset (Fin L))
    (weight : Finset (Fin L) → ℤ) (hflags : flags.card ≤ cut)
    (hweight : ∀ S, S.card ≤ cut → |weight S| ≤ U) :
    |SparseBoxes.boxSum flags free weight| ≤ ((2^L*U : ℕ) : ℤ) := by
  have hwidth := (subsetMask_isMask flags).le_width
  have hpow := Nat.pow_le_pow_right (show 1 ≤ (2 : ℕ) by decide) hwidth
  have hmul := Nat.mul_le_mul_right U hpow
  unfold SparseBoxes.boxSum
  calc
    _ ≤ ∑ leaf ∈ flags.powerset, |if flags \ free ⊆ leaf then weight leaf else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _leaf ∈ flags.powerset, (U : ℤ) := by
      apply Finset.sum_le_sum
      intro leaf hl
      have hcard := (Finset.card_le_card (Finset.mem_powerset.mp hl)).trans hflags
      split
      · exact hweight leaf hcard
      · simp
    _ = ((2^flags.card*U : ℕ) : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast hmul

end ThreeSum.BoxBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


