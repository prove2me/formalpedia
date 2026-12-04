-- Prove2me | solution 1 for AnytimeAdaVR.eq_38
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:26:05.46348+00:00
-- url     : https://prove2.me/submissions/52ca2a86-ef2f-45a8-bdbe-9d803ed9eec0

import Mathlib
import Definitions.hex_b3.hex_d8.Def_AnytimeAdaVR_paramSeq

open AnytimeAdaVR

namespace AdaAux

theorem step_fail (a a' β β' : ℝ) (ha : 1 ≤ a) (haa : a ≤ a') (hβ : 0 ≤ β) (hβ' : β' ≤ β / 2) :
    β / a ≤ 9 * (Real.log a' - Real.log a) + 2 * (β / a - β' / a') := by
  have ha0 : 0 < a := by linarith
  have ha'0 : 0 < a' := by linarith
  have h1 : Real.log a ≤ Real.log a' := Real.log_le_log ha0 haa
  have h2 : β' / a' ≤ (β / 2) / a :=
    le_trans (div_le_div_of_nonneg_right hβ' ha'0.le)
      (div_le_div_of_nonneg_left (by linarith) ha0 haa)
  have e : (β / 2) / a = (β / a) / 2 := by ring
  linarith

theorem step_succ (a a' β β' : ℝ) (ha : 1 ≤ a) (haa : a + β / 2 ≤ a') (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hβ' : β' ≤ 2 * β) :
    β / a ≤ 9 * (Real.log a' - Real.log a) + 2 * (β / a - β' / a') := by
  have ha0 : 0 < a := by linarith
  have ha'0 : 0 < a' := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = β / (2 * a) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ (by positivity)]
    linarith
  have hlog : 2 / 3 * x ≤ Real.log a' - Real.log a := by
    have h1 : 1 + x ≤ a' / a := by
      rw [le_div_iff₀ ha0]
      have e : (1 + x) * a = a + β / 2 := by
        rw [hx]
        field_simp
      linarith
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
    have h3 : Real.log (1 + x) ≤ Real.log (a' / a) := Real.log_le_log (by linarith) h1
    have h4 : Real.log (a' / a) = Real.log a' - Real.log a := Real.log_div ha'0.ne' ha0.ne'
    have h5 : 2 / 3 * x ≤ 1 - (1 + x)⁻¹ := by
      rw [← sub_nonneg]
      have e : 1 - (1 + x)⁻¹ - 2 / 3 * x = x * (1 - 2 * x) / (3 * (1 + x)) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (mul_nonneg hx0.le (by linarith)) (by linarith)
    linarith
  have h6 : β' / a' ≤ 2 * β / a :=
    le_trans (div_le_div_of_nonneg_right hβ' ha'0.le)
      (div_le_div_of_nonneg_left (by linarith) ha0 (by linarith))
  have h7 : β / a = 2 * x := by
    rw [hx]
    field_simp
  have h8 : 2 * β / a = 4 * x := by
    rw [hx]
    field_simp
    ring
  linarith

theorem S_step (a : ℝ) (b mj : ℕ) (ha : 1 ≤ a) (k : ℕ) (hk : b = 2 ^ (k + 1)) :
    2 / (b : ℝ) / a ≤
        9 * (Real.log (a + 2 * (mj : ℝ) / (b : ℝ) ^ 2) - Real.log a) +
          2 * (2 / (b : ℝ) / a -
            2 / ((if b ≤ 2 * mj then max (b / 2) 2 else 2 * b : ℕ) : ℝ) /
              (a + 2 * (mj : ℝ) / (b : ℝ) ^ 2)) ∧
      1 ≤ a + 2 * (mj : ℝ) / (b : ℝ) ^ 2 ∧
      ∃ k', (if b ≤ 2 * mj then max (b / 2) 2 else 2 * b) = 2 ^ (k' + 1) := by
  have hbq : b = 2 * 2 ^ k := by rw [hk, pow_succ]; ring
  have hq1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb2 : 2 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hb0 : (0 : ℝ) < b := by linarith
  have hm0 : (0 : ℝ) ≤ mj := Nat.cast_nonneg mj
  have hβ0 : 0 < 2 / (b : ℝ) := by positivity
  have hβ1 : 2 / (b : ℝ) ≤ 1 := by rw [div_le_one hb0]; exact hbR
  have hinc : 0 ≤ 2 * (mj : ℝ) / (b : ℝ) ^ 2 := by positivity
  refine ⟨?_, by linarith, ?_⟩
  · by_cases hc : b ≤ 2 * mj
    · rw [if_pos hc]
      have hb' : b ≤ 2 * max (b / 2) 2 := by
        have := Nat.le_max_left (b / 2) 2
        omega
      have hb'2 : 2 ≤ max (b / 2) 2 := Nat.le_max_right _ _
      have hb'R : (b : ℝ) ≤ 2 * ((max (b / 2) 2 : ℕ) : ℝ) := by exact_mod_cast hb'
      have hb'0 : (0 : ℝ) < ((max (b / 2) 2 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ ((max (b / 2) 2 : ℕ) : ℝ) := by exact_mod_cast hb'2
        linarith
      have hcR : (b : ℝ) ≤ 2 * mj := by exact_mod_cast hc
      refine step_succ a _ (2 / (b : ℝ)) _ ha ?_ hβ0 hβ1 ?_
      · have : 2 / (b : ℝ) / 2 ≤ 2 * (mj : ℝ) / (b : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have e : 2 / (b : ℝ) * (b : ℝ) ^ 2 = 2 * b := by field_simp
          rw [e]
          nlinarith
        linarith
      · rw [div_le_iff₀ hb'0]
        have e : 2 * (2 / (b : ℝ)) * ((max (b / 2) 2 : ℕ) : ℝ) =
            2 * (2 * ((max (b / 2) 2 : ℕ) : ℝ)) / b := by ring
        rw [e, le_div_iff₀ hb0]
        linarith
    · rw [if_neg hc]
      refine step_fail a _ (2 / (b : ℝ)) _ ha (by linarith) hβ0.le ?_
      push_cast
      apply le_of_eq
      field_simp
  · by_cases hc : b ≤ 2 * mj
    · rw [if_pos hc]
      rcases k with _ | k
      · exact ⟨0, by rw [hk]; norm_num⟩
      · refine ⟨k, ?_⟩
        have h2 : 2 ≤ 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]
          omega
        have : b / 2 = 2 ^ (k + 1) := by omega
        rw [this]
        exact max_eq_left h2
    · rw [if_neg hc]
      exact ⟨k + 1, by rw [hk]; ring⟩

theorem M_step (a : ℝ) (b mj : ℕ) (ha : 1 ≤ a) (k : ℕ) (hk : b = 2 * 4 ^ k) :
    Real.sqrt (2 / (b : ℝ)) / a ≤
        9 * (Real.log (a + Real.sqrt (2 / (b : ℝ)) * (mj : ℝ) / (b : ℝ)) - Real.log a) +
          2 * (Real.sqrt (2 / (b : ℝ)) / a -
            Real.sqrt (2 / ((if b ≤ 2 * mj then max (b / 4) 2 else 4 * b : ℕ) : ℝ)) /
              (a + Real.sqrt (2 / (b : ℝ)) * (mj : ℝ) / (b : ℝ))) ∧
      1 ≤ a + Real.sqrt (2 / (b : ℝ)) * (mj : ℝ) / (b : ℝ) ∧
      ∃ k', (if b ≤ 2 * mj then max (b / 4) 2 else 4 * b) = 2 * 4 ^ k' := by
  have hq1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hb2 : 2 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hb0 : (0 : ℝ) < b := by linarith
  have hm0 : (0 : ℝ) ≤ mj := Nat.cast_nonneg mj
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.sqrt (2 / (b : ℝ)) := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 < β := by rw [hβ]; exact Real.sqrt_pos.mpr (by positivity)
  have hβsq : β ^ 2 = 2 / (b : ℝ) := by rw [hβ]; exact Real.sq_sqrt (by positivity)
  have hβ1 : β ≤ 1 := by
    have h1 : β ^ 2 ≤ 1 := by rw [hβsq, div_le_one hb0]; exact hbR
    nlinarith
  have hinc : 0 ≤ β * (mj : ℝ) / (b : ℝ) := by positivity
  have hdiv : b = 2 ∨ ∃ q, b = 4 * q ∧ 2 ≤ q ∧ q = 2 * 4 ^ (k - 1) := by
    rcases k with _ | k
    · left; rw [hk]; norm_num
    · right
      refine ⟨2 * 4 ^ k, by rw [hk, pow_succ]; ring, ?_, by simp⟩
      have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
  refine ⟨?_, by linarith, ?_⟩
  · by_cases hc : b ≤ 2 * mj
    · rw [if_pos hc]
      have hb' : b ≤ 4 * max (b / 4) 2 := by
        have h1 := Nat.le_max_left (b / 4) 2
        have h2 := Nat.le_max_right (b / 4) 2
        rcases hdiv with h | ⟨q, hq, _, _⟩ <;> omega
      have hb'2 : 2 ≤ max (b / 4) 2 := Nat.le_max_right _ _
      have hb'R : (b : ℝ) ≤ 4 * ((max (b / 4) 2 : ℕ) : ℝ) := by exact_mod_cast hb'
      have hb'0 : (0 : ℝ) < ((max (b / 4) 2 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ ((max (b / 4) 2 : ℕ) : ℝ) := by exact_mod_cast hb'2
        linarith
      have hcR : (b : ℝ) ≤ 2 * mj := by exact_mod_cast hc
      refine step_succ a _ β _ ha ?_ hβ0 hβ1 ?_
      · have : β / 2 ≤ β * (mj : ℝ) / (b : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hb0]
          nlinarith
        linarith
      · rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, hβsq, div_le_iff₀ hb'0]
        have e : (2 : ℝ) ^ 2 * (2 / (b : ℝ)) * ((max (b / 4) 2 : ℕ) : ℝ) =
            2 * (4 * ((max (b / 4) 2 : ℕ) : ℝ)) / b := by ring
        rw [e, le_div_iff₀ hb0]
        linarith
    · rw [if_neg hc]
      refine step_fail a _ β _ ha (by linarith) hβ0.le ?_
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, hβsq]
      push_cast
      apply le_of_eq
      field_simp
      ring
  · by_cases hc : b ≤ 2 * mj
    · rw [if_pos hc]
      rcases hdiv with h | ⟨q, hq, hq2, hqk⟩
      · exact ⟨0, by rw [h]; norm_num⟩
      · refine ⟨k - 1, ?_⟩
        have : b / 4 = q := by omega
        rw [this, max_eq_left hq2, hqk]
    · rw [if_neg hc]
      exact ⟨k + 1, by rw [hk, pow_succ]; ring⟩

theorem S_fst (m : ℕ → ℕ) (j : ℕ) : (paramSeq .S m (j + 1)).1 =
    (paramSeq .S m j).1 + 2 * (m j : ℝ) / ((paramSeq .S m j).2 : ℝ) ^ 2 := rfl

theorem S_snd (m : ℕ → ℕ) (j : ℕ) : (paramSeq .S m (j + 1)).2 =
    if (paramSeq .S m j).2 ≤ 2 * m j then max ((paramSeq .S m j).2 / 2) 2
    else 2 * (paramSeq .S m j).2 := rfl

theorem M_fst (m : ℕ → ℕ) (j : ℕ) : (paramSeq .M m (j + 1)).1 =
    (paramSeq .M m j).1 +
      Real.sqrt (2 / ((paramSeq .M m j).2 : ℝ)) * (m j : ℝ) / ((paramSeq .M m j).2 : ℝ) := rfl

theorem M_snd (m : ℕ → ℕ) (j : ℕ) : (paramSeq .M m (j + 1)).2 =
    if (paramSeq .M m j).2 ≤ 2 * m j then max ((paramSeq .M m j).2 / 4) 2
    else 4 * (paramSeq .M m j).2 := rfl

theorem S_inv (m : ℕ → ℕ) : ∀ j, 1 ≤ (paramSeq .S m j).1 ∧ ∃ k, (paramSeq .S m j).2 = 2 ^ (k + 1) := by
  intro j
  induction j with
  | zero => exact ⟨le_rfl, 0, rfl⟩
  | succ j ih =>
    obtain ⟨ha, k, hk⟩ := ih
    obtain ⟨_, h2, h3⟩ := S_step _ _ (m j) ha k hk
    rw [S_fst, S_snd]
    exact ⟨h2, h3⟩

theorem M_inv (m : ℕ → ℕ) : ∀ j, 1 ≤ (paramSeq .M m j).1 ∧ ∃ k, (paramSeq .M m j).2 = 2 * 4 ^ k := by
  intro j
  induction j with
  | zero => exact ⟨le_rfl, 0, rfl⟩
  | succ j ih =>
    obtain ⟨ha, k, hk⟩ := ih
    obtain ⟨_, h2, h3⟩ := M_step _ _ (m j) ha k hk
    rw [M_fst, M_snd]
    exact ⟨h2, h3⟩

theorem S_main (m : ℕ → ℕ) (J : ℕ) :
    ∑ j ∈ Finset.range J, 2 / ((paramSeq .S m j).2 : ℝ) / (paramSeq .S m j).1 ≤
      9 * Real.log (paramSeq .S m J).1 +
        2 * (2 / ((paramSeq .S m 0).2 : ℝ) / (paramSeq .S m 0).1 -
          2 / ((paramSeq .S m J).2 : ℝ) / (paramSeq .S m J).1) := by
  induction J with
  | zero =>
    rw [Finset.sum_range_zero]
    have : (paramSeq .S m 0).1 = 1 := rfl
    rw [this, Real.log_one]
    simp
  | succ J ih =>
    obtain ⟨ha, k, hk⟩ := S_inv m J
    obtain ⟨h1, _, _⟩ := S_step _ _ (m J) ha k hk
    rw [Finset.sum_range_succ, S_fst, S_snd]
    linarith

theorem M_main (m : ℕ → ℕ) (J : ℕ) :
    ∑ j ∈ Finset.range J, Real.sqrt (2 / ((paramSeq .M m j).2 : ℝ)) / (paramSeq .M m j).1 ≤
      9 * Real.log (paramSeq .M m J).1 +
        2 * (Real.sqrt (2 / ((paramSeq .M m 0).2 : ℝ)) / (paramSeq .M m 0).1 -
          Real.sqrt (2 / ((paramSeq .M m J).2 : ℝ)) / (paramSeq .M m J).1) := by
  induction J with
  | zero =>
    rw [Finset.sum_range_zero]
    have : (paramSeq .M m 0).1 = 1 := rfl
    rw [this, Real.log_one]
    simp
  | succ J ih =>
    obtain ⟨ha, k, hk⟩ := M_inv m J
    obtain ⟨h1, _, _⟩ := M_step _ _ (m J) ha k hk
    rw [Finset.sum_range_succ, M_fst, M_snd]
    linarith

end AdaAux

theorem solution (k : SMKind) (m : ℕ → ℕ) (hm : ∀ j, m j ≤ (paramSeq k m j).2) (J : ℕ) :
    let u : ℕ → ℝ := fun j =>
      (match k with
        | .S => 2 / ((paramSeq k m j).2 : ℝ)
        | .M => Real.sqrt (2 / ((paramSeq k m j).2 : ℝ))) / (paramSeq k m j).1
    (∑ j ∈ Finset.range J, u j ≤ 9 * Real.log (paramSeq k m J).1 + 2 * (u 0 - u J)) ∧
    9 * Real.log (paramSeq k m J).1 + 2 * (u 0 - u J) ≤ 9 * Real.log (paramSeq k m J).1 + 2 := by
  cases k
  · intro u
    refine ⟨AdaAux.S_main m J, ?_⟩
    have h0 : u 0 = 1 := by
      show 2 / (((2 : ℕ) : ℝ)) / (1 : ℝ) = 1
      norm_num
    have hJ : 0 ≤ u J := by
      obtain ⟨ha, _⟩ := AdaAux.S_inv m J
      show 0 ≤ 2 / ((paramSeq .S m J).2 : ℝ) / (paramSeq .S m J).1
      have : (0 : ℝ) ≤ (paramSeq .S m J).1 := by linarith
      positivity
    linarith
  · intro u
    refine ⟨AdaAux.M_main m J, ?_⟩
    have h0 : u 0 = 1 := by
      show Real.sqrt (2 / (((2 : ℕ) : ℝ))) / (1 : ℝ) = 1
      norm_num
    have hJ : 0 ≤ u J := by
      obtain ⟨ha, _⟩ := AdaAux.M_inv m J
      show 0 ≤ Real.sqrt (2 / ((paramSeq .M m J).2 : ℝ)) / (paramSeq .M m J).1
      have : (0 : ℝ) ≤ (paramSeq .M m J).1 := by linarith
      positivity
    linarith
