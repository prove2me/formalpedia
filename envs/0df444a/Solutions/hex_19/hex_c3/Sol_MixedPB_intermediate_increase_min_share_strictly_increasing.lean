-- Prove2me | solution 1 for MixedPB.intermediate_increase_min_share_strictly_increasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:42:40.349952+00:00
-- url     : https://prove2.me/submissions/f2968f9b-ee00-428a-98b7-7737de867d21

import Theorems.hex_c6.hex_69.Thm_MixedPB_min_share_strictly_increasing_in_share
import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (x y : ℕ)
    (hxy : x < y) (π b b' : Fin n → ℝ) (s s' : ℝ)
    (hb : IsIntermediateIncrease I P₀ α β x π b)
    (hb' : IsIntermediateIncrease I P₀ α β y π b')
    (hs : IsMinimumVoterBudgetShare I π b s) (hs' : IsMinimumVoterBudgetShare I π b' s') :
    s < s' := by
  have hB := I.budget_pos
  have h0 : 0 ≤ IncreasedShare I α β x := by
    unfold IncreasedShare
    have : 0 ≤ (x : ℝ) * β / I.budget :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg x) hβ.le) hB.le
    linarith
  have hlt : IncreasedShare I α β x < IncreasedShare I α β y := by
    unfold IncreasedShare
    have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
    have : (x : ℝ) * β < y * β := mul_lt_mul_of_pos_right hxy' hβ
    have := div_lt_div_of_pos_right this hB
    linarith
  exact min_share_strictly_increasing_in_share I _ _ h0 hlt π b b' s s' hb.2 hb'.2 hs hs'
