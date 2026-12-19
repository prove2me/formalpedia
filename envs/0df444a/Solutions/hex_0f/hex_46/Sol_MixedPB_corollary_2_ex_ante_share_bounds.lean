-- Prove2me | solution 1 for MixedPB.corollary_2_ex_ante_share_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:26:15.950385+00:00
-- url     : https://prove2.me/submissions/3a99fd99-b9c3-4c45-a666-492b5c210a89

import Theorems.hex_aa.hex_0d.Thm_MixedPB_min_share_bounds
import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α β αPlus : ℝ) (x : ℕ)
    (π b : Fin n → ℝ) (hB : B_MES = costSet I P₀ + α * I.budget)
    (h : IsExAnteIncrease I P₀ α β x π b)
    (hα : IsMinimumVoterBudgetShare I π b αPlus) :
    IncreasedShare I α β x ≤ αPlus ∧ αPlus ≤ (B_MES + (x : ℝ) * β) / I.budget := by
  obtain ⟨h0, hfeas, hreb⟩ := h
  refine min_share_bounds I (IncreasedShare I α β x) (B_MES + (x : ℝ) * β) P₀ h0 ?_ π b
    hfeas hreb αPlus hα
  have hBpos := I.budget_pos
  unfold IncreasedShare
  rw [hB, add_mul, div_mul_cancel₀ _ hBpos.ne']
  linarith
