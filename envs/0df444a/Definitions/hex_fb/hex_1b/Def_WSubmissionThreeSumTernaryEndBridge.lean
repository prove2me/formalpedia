-- Prove2me | Definitions.hex_fb.hex_1b.Def_WSubmissionThreeSumTernaryEndBridge
-- name    : WSubmissionThreeSumTernaryEndBridge
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:40:41.227593+00:00
-- url     : https://prove2.me/theorems/fb1b630f-d3c0-5e9c-aa3d-92442a4fc143
-- title:
--   W module Submission.ThreeSum.TernaryEndBridge
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a7.hex_11.Def_WSubmissionThreeSumApspRunningTimesSec3Theorem22ThreeSumLayout
import Definitions.hex_ea.hex_66.Def_WSubmissionThreeSumApspRunningTimesFromClaimsBounds
import Definitions.hex_6e.hex_4d.Def_WSubmissionThreeSumApspStatementsExponents
import Definitions.hex_5e.hex_b3.Def_WSubmissionThreeSumApspLangToMachine
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exponent-independent transfer of a concrete 3SUM solver

This is only the existing compiler and end-statement transfer, generalized
over the natural running-time function and rational exponent.  Every premise
is an actual executable task contract, a polynomial resource proof, or a
bound on that executable's own running time.  The benchmark definition is
imported unchanged.
-/

namespace ThreeSum.TernaryEndBridge

open Light

noncomputable section

theorem realized_of_solves {P : Program} {p : ℕ}
    {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hs : Solves s3Task P p T need) (hp : PolyNeed need) :
    ThreeSumApsp.WordRam.Realized EndStatement.ThreeSum (timeUpTo T) :=
  Light.Sec3.realized_threeSum _ (hs.solvedIn hp)

theorem solvedAt_of_solves {κ : ℕ} {P : Program} {p : ℕ}
    {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need} {a : ℝ}
    (hs : Solves s3Task P p T need) (hp : PolyNeed need)
    (ht : ∀ᶠ n : ℕ in Filter.atTop,
      timeUpTo T n ((n : ℝ) ^ (κ : ℝ)) ≤ (n : ℝ) ^ a) :
    ThreeSumApsp.WordRam.SolvedInTimeAt EndStatement.ThreeSum κ a 0 := by
  apply ThreeSumApsp.FromClaims.solvedAt_of_realized
    (timeUpTo T) κ (realized_of_solves hs hp) (C := 1)
  simpa only [pow_zero, mul_one, one_mul] using ht

/-- A uniform natural bound on the actual admissible magnitude parameters
also bounds the real finite supremum used by the existing compiler. -/
theorem timeUpTo_eventually_of_uniform {κ : ℕ} {T : ℕ → ℕ → ℕ} {a : ℝ}
    (ht : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ U : ℕ, U ≤ n ^ κ → (T n U : ℝ) ≤ (n : ℝ) ^ a) :
    ∀ᶠ n : ℕ in Filter.atTop,
      timeUpTo T n ((n : ℝ) ^ (κ : ℝ)) ≤ (n : ℝ) ^ a := by
  filter_upwards [ht] with n hn
  apply timeUpTo_le
  intro U hU
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) ^ (κ : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hcast : (U : ℝ) ≤ (n : ℝ) ^ (κ : ℝ) :=
    hU.trans (max_le le_rfl hnonneg)
  rw [Real.rpow_natCast] at hcast
  have hnat : U ≤ n ^ κ := by exact_mod_cast hcast
  exact hn U hnat

/-- An executable solver for every fixed magnitude exponent, together with
its own proved running time, gives the exact rational benchmark statement. -/
theorem endStatement_of_solvers {r : ℚ} (hr : 0 ≤ r)
    (h : ∀ κ : ℕ,
      ∃ (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need),
        Solves s3Task P p T need ∧ PolyNeed need ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          timeUpTo T n ((n : ℝ) ^ (κ : ℝ)) ≤ (n : ℝ) ^ (r : ℝ)) :
    EndStatement.ThreeSum.SolvedInTime r := by
  have hall : ThreeSumApsp.WordRam.SolvedInTime EndStatement.ThreeSum (r : ℝ) 0 := by
    intro κ
    obtain ⟨P, p, T, need, hs, hp, ht⟩ := h κ
    exact solvedAt_of_solves hs hp ht
  exact hall.endStatement rfl hr

theorem endStatement_of_uniform_solvers {r : ℚ} (hr : 0 ≤ r)
    (h : ∀ κ : ℕ,
      ∃ (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need),
        Solves s3Task P p T need ∧ PolyNeed need ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ U : ℕ, U ≤ n ^ κ → (T n U : ℝ) ≤ (n : ℝ) ^ (r : ℝ)) :
    EndStatement.ThreeSum.SolvedInTime r := by
  apply endStatement_of_solvers hr
  intro κ
  obtain ⟨P, p, T, need, hs, hp, ht⟩ := h κ
  exact ⟨P, p, T, need, hs, hp, timeUpTo_eventually_of_uniform ht⟩

end
end ThreeSum.TernaryEndBridge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


