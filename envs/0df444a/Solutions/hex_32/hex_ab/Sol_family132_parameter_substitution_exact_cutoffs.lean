-- Prove2me | solution 1 for family132_parameter_substitution_exact_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T15:25:07.95801+00:00
-- url     : https://prove2.me/submissions/a136a479-6a0b-432e-bae3-355cf53fe704

import Mathlib

set_option autoImplicit false

namespace Family132Parameters

def height (M : ℕ) : ℕ := Nat.log2 (2 * M ^ 2) + 1

/-- The least natural square root rounded upward, for positive inputs. -/
def ceilingRoot (M : ℕ) : ℕ := Nat.sqrt (M - 1) + 1

private theorem dyadic_bounds (M : ℕ) (hM : 0 < M) :
    let m := Nat.log 2 M
    2 ^ m ≤ M ∧ height M ≤ 2 * m + 3 := by
  let m := Nat.log 2 M
  have hlo : 2 ^ m ≤ M := Nat.pow_log_le_self 2 hM.ne'
  have hhi : M < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hs : M ^ 2 < (2 ^ (m + 1)) ^ 2 := Nat.pow_lt_pow_left hhi (by decide)
  have hp : 2 * (2 ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 3) := by
    calc
      2 * (2 ^ (m + 1)) ^ 2 = (2 : ℕ) ^ 1 * 2 ^ ((m + 1) * 2) := by rw [pow_mul]; rfl
      _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
  have hlt : 2 * M ^ 2 < 2 ^ (2 * m + 3) :=
    hp ▸ Nat.mul_lt_mul_of_pos_left hs (by decide)
  have hne : 2 * M ^ 2 ≠ 0 := by positivity
  rw [height, Nat.log2_eq_log_two]
  exact ⟨hlo, Nat.log_lt_of_lt_pow hne hlt⟩

private theorem budget_dyadic (m : ℕ) (hm : 7 ≤ m) : (2 * m + 5) ^ 2 ≤ 4 * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (2 * (m + 1) + 5) ^ 2 ≤ 2 * (2 * m + 5) ^ 2 := by
      calc
        (2 * (m + 1) + 5) ^ 2 ≤ (2 * (m + 1) + 5) ^ 2 + (4 * m ^ 2 + 12 * m + 1) :=
          Nat.le_add_right _ _
        _ = 2 * (2 * m + 5) ^ 2 := by ring
    calc
      (2 * (m + 1) + 5) ^ 2 ≤ 2 * (2 * m + 5) ^ 2 := hstep
      _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (m + 1) := by rw [pow_succ]; ring

private theorem label_dyadic (m : ℕ) (hm : 9 ≤ m) : (2 * m + 2) ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (2 * (m + 1) + 2) ^ 2 ≤ 2 * (2 * m + 2) ^ 2 := by
      have hs : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hh : (2 * (m + 1) + 2) ^ 2 + 8 ≤ 2 * (2 * m + 2) ^ 2 + 8 := by
        calc
          (2 * (m + 1) + 2) ^ 2 + 8 ≤ (2 * (m + 1) + 2) ^ 2 + 4 * m ^ 2 := by omega
          _ = 2 * (2 * m + 2) ^ 2 + 8 := by ring
      exact Nat.le_of_add_le_add_right hh
    calc
      (2 * (m + 1) + 2) ^ 2 ≤ 2 * (2 * m + 2) ^ 2 := hstep
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

private theorem small_parameters : ∀ i : Fin 512,
    ((height i.val + 2) ^ 2 ≤ 4 * i.val ↔ 57 ≤ i.val) ∧
    (81 ≤ i.val → ((height i.val ≤ ceilingRoot i.val) ↔ 290 ≤ i.val)) := by
  decide +kernel

theorem exact_budget (M : ℕ) : (height M + 2) ^ 2 ≤ 4 * M ↔ 57 ≤ M := by
  by_cases hm : M < 512
  · exact (small_parameters ⟨M, hm⟩).1
  have hm0 : 0 < M := by omega
  let m := Nat.log 2 M
  have hm7 : 7 ≤ m := Nat.le_log_of_pow_le (by decide) (show 2 ^ 7 ≤ M by omega)
  obtain ⟨hlo,hhi⟩ := dyadic_bounds M hm0
  have hsq : (height M + 2) ^ 2 ≤ (2 * m + 5) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hp := (hsq.trans (budget_dyadic m hm7)).trans (Nat.mul_le_mul_left 4 hlo)
  exact iff_of_true hp (by omega)

theorem labels_fit_iff (M : ℕ) (hm81 : 81 ≤ M) : height M ≤ ceilingRoot M ↔ 290 ≤ M := by
  by_cases hm : M < 512
  · exact (small_parameters ⟨M, hm⟩).2 hm81
  let m := Nat.log 2 M
  have hm9 : 9 ≤ m := Nat.le_log_of_pow_le (by decide) (show 2 ^ 9 ≤ M by omega)
  obtain ⟨hlo,hhi⟩ := dyadic_bounds M (by omega)
  have hlog : Nat.log2 (2 * M ^ 2) ≤ 2 * m + 2 := by unfold height at hhi; omega
  have hsq : (Nat.log2 (2 * M ^ 2)) ^ 2 < M :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.pow_le_pow_left hlog 2) (label_dyadic m hm9)) hlo
  have hsqrt : Nat.log2 (2 * M ^ 2) ≤ Nat.sqrt (M - 1) :=
    Nat.le_sqrt'.2 (by omega)
  exact iff_of_true (Nat.add_le_add_right hsqrt 1) (by omega)

theorem ceilingRoot_spec (M : ℕ) (hM : 0 < M) :
    M ≤ ceilingRoot M ^ 2 ∧ ∀ r : ℕ, M ≤ r ^ 2 → ceilingRoot M ≤ r := by
  unfold ceilingRoot
  have hi : M - 1 < (Nat.sqrt (M - 1) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  refine ⟨by omega, ?_⟩
  intro r hr
  have hh : M - 1 < r ^ 2 := by omega
  exact (Nat.sqrt_lt'.2 hh)

theorem widened_label_budget (M : ℕ) (hM : 57 ≤ M) :
    (max (ceilingRoot M) (height M)) ^ 2 ≤ 4 * M := by
  have hs : 1 ≤ Nat.sqrt M := Nat.le_sqrt'.2 (by omega)
  have hm := Nat.sqrt_le_sqrt (Nat.sub_le M 1)
  have hc : ceilingRoot M ≤ 2 * Nat.sqrt M := by unfold ceilingRoot; omega
  have hr : ceilingRoot M ^ 2 ≤ 4 * M := by
    calc
      ceilingRoot M ^ 2 ≤ (2 * Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left hc 2
      _ = 4 * Nat.sqrt M ^ 2 := by ring
      _ ≤ 4 * M := Nat.mul_le_mul_left _ (Nat.sqrt_le' M)
  have ht := (exact_budget M).2 hM
  have hh : height M ^ 2 ≤ 4 * M :=
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2).trans ht
  rcases le_total (ceilingRoot M) (height M) with h | h
  · simpa only [max_eq_right h] using hh
  · simpa only [max_eq_left h] using hr

end Family132Parameters

theorem solution :
    let h := fun M : ℕ => Nat.log2 (2 * M ^ 2) + 1
    let r := fun M : ℕ => Nat.sqrt (M - 1) + 1
    (∀ M : ℕ, (h M + 2) ^ 2 ≤ 4 * M ↔ 57 ≤ M) ∧
    (∀ M : ℕ, 81 ≤ M → (h M ≤ r M ↔ 290 ≤ M)) ∧
    (∀ M : ℕ, 0 < M → M ≤ r M ^ 2 ∧ ∀ z : ℕ, M ≤ z ^ 2 → r M ≤ z) ∧
    (∀ M : ℕ, 57 ≤ M → (max (r M) (h M)) ^ 2 ≤ 4 * M) := by
  exact ⟨Family132Parameters.exact_budget, Family132Parameters.labels_fit_iff,
    Family132Parameters.ceilingRoot_spec, Family132Parameters.widened_label_budget⟩
