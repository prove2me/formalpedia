-- Prove2me | solution 1 for HlawkaTrial.threshold_from_upper
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:39:47.092614+00:00
-- url     : https://prove2.me/submissions/0c8231ff-6ef3-4ae5-8ac9-dd73547251ad

import Theorems.hex_3e.hex_b2.Thm_HlawkaSchatten_LpThreshold_cyclicConstant_le_one_below
import Theorems.hex_55.hex_17.Thm_HlawkaSchatten_DiagonalConstruction_cyclicConstant_ge_one
import Theorems.hex_9f.hex_ac.Thm_HlawkaSchatten_DiagonalConstruction_real_bound_of_fin_three
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction


namespace HlawkaTrial
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
noncomputable def pW := Real.log 3 / Real.log (3 / 2)

theorem threshold_bounds : (5 / 2 : ℝ) ≤ pW ∧ pW ≤ 4 := by
  have hd := Real.log_pos (by norm_num : 1 < (3/2 : ℝ))
  have hlo := Real.log_le_log (by norm_num : 0 < (3/2 : ℝ)^5)
    (by norm_num : (3/2 : ℝ)^5 ≤ (3 : ℝ)^2)
  have hhi := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ (3/2 : ℝ)^4)
  rw [Real.log_pow, Real.log_pow] at hlo
  rw [Real.log_pow] at hhi
  unfold pW
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
end HlawkaTrial


namespace HlawkaTrial
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem threshold_strict : 2 < pW ∧ pW ≤ 4 :=
  ⟨lt_of_lt_of_le (by norm_num : (2 : ℝ) < 5/2) threshold_bounds.1, threshold_bounds.2⟩

end HlawkaTrial

open HlawkaTrial

theorem solution
    (h : ∀ p : ℝ, (Real.log 3 / Real.log (3 / 2)) ≤ p → p ≤ 4 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p)) (n : ℕ) :
    HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1 := by
  have h3 := h pW le_rfl threshold_strict.2
  have atThreshold : cyclicConstant pW = 1 := by
    exact le_antisymm (HlawkaSchatten.LpThreshold.cyclicConstant_le_one_below
      _ threshold_strict.1.le le_rfl) (cyclicConstant_ge_one (by linarith [threshold_strict.1]))
  rw [atThreshold] at h3
  have hp : (1 : ℝ) < pW := lt_trans (by norm_num : (1 : ℝ) < 2) threshold_strict.1
  exact real_bound_of_fin_three (p := pW) hp (by norm_num) h3
