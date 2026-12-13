-- Prove2me | Definitions.hex_53.hex_fc.Def_TG7b
-- name    : TG7b
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T03:24:44.68149+00:00
-- url     : https://prove2.me/theorems/53fc7209-826b-5850-8964-55b52aecf82a
-- title:
--   Type I port chunk TG7b
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG7b
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_49.hex_3b.Def_TG7_InnerSums
import Mathlib
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

/-- `√c₀` for the corrected constant `c₀ = 31.521` (as in the repository). -/
noncomputable def cf₀ : ℝ := 31.521

/-- `c₂ = 6π/(5√c₀)` for the corrected constant `cf₀`. -/
noncomputable def cf₂ : ℝ := 6 * π / (5 * √cf₀)

theorem sqrt_cf₀_bounds : 5.6143 ≤ √cf₀ ∧ √cf₀ ≤ 5.6144 := by
  unfold cf₀
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem cf₂_bounds : 0.6714 ≤ cf₂ ∧ cf₂ ≤ 0.6715 := by
  obtain ⟨h1, h2⟩ := sqrt_cf₀_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  unfold cf₂
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

end TernaryGoldbach.MinorArcs


