-- Prove2me | solution 1 for BudgetWelfare.proposition_4_alphaStar_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:22.767118+00:00
-- url     : https://prove2.me/submissions/7782d1cb-767f-416b-b701-732bd10eb476

import Mathlib
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta

namespace BudgetWelfare.P4

theorem term_le (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    (n : ℝ) * ℓ / ((n : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) - 1)) ≤ (n : ℝ) / (2 * Real.sqrt n - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hs : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hd1 : 0 < (n : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
  have hd2 : 0 < 2 * Real.sqrt n - 1 := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg ((ℓ : ℝ) - Real.sqrt n)]

end BudgetWelfare.P4

open BudgetWelfare in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    alphaStar n ≤ (n : ℝ) / (2 * Real.sqrt n - 1) := by
  unfold alphaStar
  have h : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  rw [dif_pos h]
  refine Finset.sup'_le h _ ?_
  intro ℓ hℓ
  exact P4.term_le n ℓ hn (Finset.mem_Icc.mp hℓ).1
