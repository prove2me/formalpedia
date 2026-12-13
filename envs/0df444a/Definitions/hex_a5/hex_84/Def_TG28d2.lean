-- Prove2me | Definitions.hex_a5.hex_84.Def_TG28d2
-- name    : TG28d2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T03:42:08.964047+00:00
-- url     : https://prove2.me/theorems/a584a1ec-2f6f-511b-9d40-a7f7a7d89f40
-- title:
--   Type I port chunk TG28d2
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG28d2
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_b7.hex_9d.Def_TG28d
import Mathlib
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem sqrt_c₀_bounds : 5.6568 ≤ √c₀ ∧ √c₀ ≤ 5.657 := by
  unfold c₀
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem c₂_bounds : 0.6664 ≤ c₂ ∧ c₂ ≤ 0.6665 := by
  obtain ⟨h1, h2⟩ := sqrt_c₀_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  unfold c₂
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

end TernaryGoldbach.MinorArcs


