-- Prove2me | solution 1 for ChoresWMMS.canonical_expensive_twice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:10:11.159175+00:00
-- url     : https://prove2.me/submissions/918ed372-931b-4138-85d2-69bb1c05934d

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

open ChoresWMMS Finset

theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (i : Fin n) :
    (∀ e, WMMS I i < I.v i e → 2 * WMMS I i ≤ I.v i e) ∧
    (∀ (S : Finset (Fin m)) (e₁ e₂ : Fin m), e₁ ∈ S → e₂ ∈ S → e₁ ≠ e₂ →
      WMMS I i < I.v i e₁ → WMMS I i < I.v i e₂ → 3 * WMMS I i < I.cost i S) := by
  obtain ⟨hV, _, _, hwp, _, hvp, _, hW⟩ := hI
  have hW0 : 0 < I.w 0 := hV.1 0
  have key : ∀ e, WMMS I i < I.v i e → 2 * WMMS I i ≤ I.v i e := by
    intro e he
    rw [hW] at he ⊢
    obtain ⟨p, hp⟩ := hwp i
    obtain ⟨q, hq⟩ := hvp i e
    rw [hp, hq] at he ⊢
    have hqp : q < p := by
      by_contra hcon
      rw [not_lt] at hcon
      have : (2 : ℝ) ^ p ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hcon
      have : I.w 0 / 2 ^ q ≤ I.w 0 / 2 ^ p := div_le_div_of_nonneg_left hW0.le (by positivity) this
      linarith
    obtain ⟨r, rfl⟩ : ∃ r, p = q + 1 + r := ⟨p - q - 1, by omega⟩
    rw [pow_add, pow_succ]
    have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) < 2 ^ q := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h2]
    nlinarith [mul_pos hW0 h2]
  refine ⟨key, ?_⟩
  intro S e₁ e₂ h1 h2 hne he1 he2
  have hWpos : 0 < WMMS I i := by rw [hW]; exact hV.1 i
  have k1 := key e₁ he1
  have k2 := key e₂ he2
  have hsub : ({e₁, e₂} : Finset (Fin m)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have : I.v i e₁ + I.v i e₂ ≤ I.cost i S := by
    unfold Instance.cost
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hV.2 i x
  linarith
