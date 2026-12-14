-- Prove2me | Definitions.hex_92.hex_84.Def_WSubmissionThreeSumTernaryHybridCosts
-- name    : WSubmissionThreeSumTernaryHybridCosts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:41:21.412717+00:00
-- url     : https://prove2.me/theorems/9284fec4-3854-5c0d-a8b0-3db59cc7c989
-- title:
--   W module Submission.ThreeSum.TernaryHybridCosts
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_8e.hex_93.Def_WSubmissionThreeSumTernaryHybridCore
import Definitions.hex_fb.hex_1b.Def_WSubmissionThreeSumTernaryEndBridge
import Definitions.hex_5e.hex_b3.Def_WSubmissionThreeSumApspLangToMachine
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Running time of the generic concrete hybrid wrapper

A proved bound for the actual fast executable supplies the same bound with
arbitrarily small slack after the fixed power/caller overhead.  Both runtime
guards and all natural supplied magnitude bounds are retained.
-/

namespace ThreeSum.TernaryHybridCosts

open Light StageBounds Filter

noncomputable section

def fastTime (T : ℕ → ℕ) (κ n : ℕ) : ℕ :=
  T n + LightNatPower.time κ + 1000

theorem time_of_large {T : ℕ → ℕ} {κ cutoff n U : ℕ}
    (hn : cutoff ≤ n) (hU : U ≤ n^κ) :
    TernaryHybridCore.time T κ cutoff n U = fastTime T κ n := by
  simp only [TernaryHybridCore.time,fastTime,
    if_neg (not_or_intro (Nat.not_lt.mpr hn) (Nat.not_lt.mpr hU))]

theorem fastTime_powerBound {T : ℕ → ℕ} {a : ℝ}
    (hT : PowerBound T a) (ha : 0 ≤ a) (κ : ℕ) :
    PowerBound (fastTime T κ) a := by
  have hp := (PowerBound.const (LightNatPower.time κ)).mono_exponent ha
  have hc := (PowerBound.const 1000).mono_exponent ha
  exact (hT.add_same hp).add_same hc

/-- A single eventual size threshold bounds every admissible natural U. -/
theorem time_eventually_uniform {T : ℕ → ℕ} {a b : ℝ}
    (hT : PowerBound T a) (ha : 0 ≤ a) (hab : a < b) (κ cutoff : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ U : ℕ, U ≤ n^κ →
      (TernaryHybridCore.time T κ cutoff n U : ℝ) ≤ (n : ℝ)^b := by
  have ht := fastTime_powerBound hT ha κ (b-a) (sub_pos.mpr hab)
  filter_upwards [ht,eventually_ge_atTop cutoff] with n hn hcut
  intro U hU
  rw [time_of_large hcut hU]
  simpa only [add_sub_cancel] using hn

theorem timeUpTo_eventually {T : ℕ → ℕ} {a b : ℝ}
    (hT : PowerBound T a) (ha : 0 ≤ a) (hab : a < b) (κ cutoff : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      timeUpTo (TernaryHybridCore.time T κ cutoff) n ((n : ℝ)^(κ : ℝ)) ≤
        (n : ℝ)^b :=
  TernaryEndBridge.timeUpTo_eventually_of_uniform
    (time_eventually_uniform hT ha hab κ cutoff)

end
end ThreeSum.TernaryHybridCosts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


