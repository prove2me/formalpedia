-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.hlawka_holds_five_halves
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T21:51:25.243139+00:00
-- url     : https://prove2.me/submissions/4d4796a5-5935-455b-9781-7e1af2552248

import Theorems.hex_9e.hex_0c.Thm_HlawkaSchatten_LpThreshold_hlawka_holds_below
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ n : ℕ, HasHlawkaConstant (lpNorm (5 / 2) : (Fin n → ℝ) → ℝ) 1 := by
  have hlog_pos := Real.log_pos (by norm_num : 1 < (3 / 2 : ℝ))
  have hlog := Real.log_le_log (by norm_num : 0 < (3 / 2 : ℝ) ^ 5)
    (by norm_num : (3 / 2 : ℝ) ^ 5 ≤ (3 : ℝ) ^ 2)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hupper : (5 / 2 : ℝ) ≤ Real.log 3 / Real.log (3 / 2) :=
    (le_div_iff₀ hlog_pos).mpr (by linarith)
  exact HlawkaSchatten.LpThreshold.hlawka_holds_below (5 / 2) (by norm_num) hupper
