-- Prove2me | solution 1 for ChoresWMMS.theorem_4_final_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:51:30.873756+00:00
-- url     : https://prove2.me/submissions/e70ebafe-2a4b-43b1-ac0b-f68b12d561d2

import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.unusedVariables false

namespace ChoresWMMS.T4F

lemma sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

end ChoresWMMS.T4F

open ChoresWMMS.T4F in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (β α : ℕ → ℝ) (hβ0 : ∀ i, 1 ≤ i → i ≤ k - 1 → 0 ≤ β i)
    (hβ1 : ∀ i, 1 ≤ i → i ≤ k - 1 → β i < 1)
    (hmid : ∀ i, 2 ≤ i → i ≤ k - 1 → 2 - 4 / (2 : ℝ) ^ k + β i - β (i - 1) ≤ α i) :
    (∃ i, 2 ≤ i ∧ i ≤ k - 1 ∧ 2 - 4 / (2 : ℝ) ^ k - 1 / ((k : ℝ) - 2) < α i) ∧
      2 - ε < 2 - 4 / (2 : ℝ) ^ k - 1 / ((k : ℝ) - 2) := by
  have he2 : ε ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hk5 : 5 ≤ k := by
    have : (4 : ℝ) < k := lt_trans h4 hk
    exact_mod_cast this
  have hK : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hK2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  set c : ℝ := 2 - 4 / (2 : ℝ) ^ k with hc
  constructor
  · by_contra hne
    push Not at hne
    -- every difference is at most -1/(k-2)
    have hd : ∀ i, 2 ≤ i → i ≤ k - 1 → β i - β (i - 1) ≤ -(1 / ((k : ℝ) - 2)) := by
      intro i h2 hi
      have := hmid i h2 hi
      have := hne i h2 hi
      linarith
    have hind : ∀ j, 1 ≤ j → j ≤ k - 1 → β j ≤ β 1 - ((j : ℝ) - 1) / ((k : ℝ) - 2) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base => intro _; simp
      | succ j hj ih =>
        intro hjk
        have h1 := ih (by omega)
        have h2 := hd (j + 1) (by omega) hjk
        simp only [Nat.add_sub_cancel] at h2
        push_cast
        have : ((j : ℝ) + 1 - 1) / ((k : ℝ) - 2) =
            ((j : ℝ) - 1) / ((k : ℝ) - 2) + 1 / ((k : ℝ) - 2) := by
          field_simp; ring
        rw [this]
        linarith
    have hend := hind (k - 1) (by omega) le_rfl
    have hcast : ((k - 1 : ℕ) : ℝ) - 1 = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, div_self hK2.ne'] at hend
    have := hβ0 (k - 1) (by omega) le_rfl
    have := hβ1 1 le_rfl (by omega)
    linarith
  · -- 4/2^k + 1/(k-2) < ε
    have hpow : ((k : ℝ)) ^ 2 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast sq_le_two_pow k (by omega)
    have ha : 4 / (2 : ℝ) ^ k ≤ 4 / (k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    have hb : 1 / ((k : ℝ) - 2) ≤ 5 / (3 * k) := by
      rw [div_le_div_iff₀ hK2 (by positivity)]; linarith
    have ha' : 4 / (k : ℝ) ^ 2 ≤ 4 / (5 * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hsum : 4 / (2 : ℝ) ^ k + 1 / ((k : ℝ) - 2) ≤ 37 / (15 * k) := by
      have : 4 / (5 * (k : ℝ)) + 5 / (3 * k) = 37 / (15 * k) := by
        field_simp; ring
      linarith
    have hε2 : 4 / (k : ℝ) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith
    have hsq : (37 / (15 * (k : ℝ))) ^ 2 ≤ 4 / k := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hnn : 0 ≤ 4 / (2 : ℝ) ^ k + 1 / ((k : ℝ) - 2) := by positivity
    have hlt : (4 / (2 : ℝ) ^ k + 1 / ((k : ℝ) - 2)) ^ 2 < ε ^ 2 := by
      calc (4 / (2 : ℝ) ^ k + 1 / ((k : ℝ) - 2)) ^ 2 ≤ (37 / (15 * (k : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hnn hsum 2
        _ ≤ 4 / k := hsq
        _ < ε ^ 2 := hε2
    have := lt_of_pow_lt_pow_left₀ 2 hε0.le hlt
    linarith
