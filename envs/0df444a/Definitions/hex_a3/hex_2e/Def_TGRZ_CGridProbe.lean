-- Prove2me | Definitions.hex_a3.hex_2e.Def_TGRZ_CGridProbe
-- name    : TGRZ_CGridProbe
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T10:51:19.494938+00:00
-- url     : https://prove2.me/theorems/a32e23bb-bcab-5e45-9e43-b62ede7daa6d
-- title:
--   probe: sqf case split, tm unfold, moebius bound
-- statement:
--   Probe for the REPL failure.

import Mathlib
import Definitions.hex_12.hex_44.Def_TGRZ_CGridA0
import Definitions.hex_33.hex_d6.Def_TGRZ_CGridA2
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
namespace CGrid

example (v : ℕ) : sqf v = true ∨ sqf v = false := by cases h : sqf v <;> simp [h]

example (A Lh v : ℕ) : tm A Lh v = if sqf v then bup A Lh v else 0 := rfl

example (v : ℕ) : |(μ v : ℝ)| ≤ 1 := by
  have hμℤ : |(μ v : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  rw [← Int.cast_abs, ← Int.cast_one]
  exact_mod_cast hμℤ

end CGrid
end TernaryGoldbach.Prelim


