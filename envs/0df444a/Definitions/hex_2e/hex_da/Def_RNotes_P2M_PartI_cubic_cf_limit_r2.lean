-- Prove2me | Definitions.hex_2e.hex_da.Def_RNotes_P2M_PartI_cubic_cf_limit_r2
-- name    : RNotes_P2M_PartI_cubic_cf_limit_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:25:16.613898+00:00
-- url     : https://prove2.me/theorems/2eda8a68-1329-59e7-b3fc-c6d0d7face9d
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_limit
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 68 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_limit of the rnote repository at 702b352d.

import Definitions.hex_96.hex_fe.Def_RNotes_P2M_PartI_cubic_cf_finite_r2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_66.hex_c0.Def_RNotes_Foundation_QPochhammerRate
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Cubic continued fraction: passage from finite polynomials to limits.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology
open scoped BigOperators

noncomputable section

/-- Our `qGauss` agrees with the qseries library's Gaussian binomial coefficient. -/
theorem qGauss_eq_gaussianBinom (Q : ℂ) : ∀ M j,
    qGauss Q M j = RNotesQseries.gaussianBinom Q M j := by
  intro M
  induction M with
  | zero =>
    intro j
    cases j with
    | zero => simp [qGauss]
    | succ j => simp [qGauss]
  | succ M ih =>
    intro j
    cases j with
    | zero => simp [qGauss]
    | succ j =>
      by_cases hj : j ≤ M
      · rw [qGauss_pascal, ih j, ih (j+1)]
        have h : RNotesQseries.gaussianBinom Q (M+1) (j+1) =
            Q^(j+1) * RNotesQseries.gaussianBinom Q M (j+1) +
              RNotesQseries.gaussianBinom Q M j :=
          RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt Q M j hj
        rw [h]
        ring
      · have hj1 : M + 1 < j + 1 := by omega
        rw [qGauss_eq_zero_of_lt Q (M+1) (j+1) hj1,
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt Q hj1]

/-- Product formula for `qGauss`. -/
theorem qGauss_mul_qPoch (Q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    qGauss Q M j * RNotesQseries.qPochhammer Q j *
      RNotesQseries.qPochhammer Q (M-j) = RNotesQseries.qPochhammer Q M := by
  rw [qGauss_eq_gaussianBinom]
  exact RNotesQseries.PartI.Ch03.gaussianBinom_mul_qPochhammer_eq Q M j hj

/-- The infinite q-Pochhammer products are nonzero. -/
theorem qPoch_inf_ne_zero (Q : ℂ) (hQ : ‖Q‖ < 1) :
    RNotes.qPochhammerInfinity Q Q ≠ 0 ∧ RNotes.qPochhammerInfinity (-Q) Q ≠ 0 := by
  constructor
  · exact RNotes.eulerPochhammerInfinity_ne_zero Q hQ
  · apply RNotes.qPochhammerInfinity_ne_zero
    · exact hQ
    · intro n
      rw [RNotes.qPochhammerFactor]
      intro h
      have h1 : Q * Q ^ n = -1 := by
        have h' : 1 = -Q * Q ^ n := sub_eq_zero.mp h
        linear_combination h'
      have hnorm : ‖Q‖ ^ (n+1) = 1 := by
        rw [← norm_pow, pow_succ', h1]
        simp
      have hlt : ‖Q‖ ^ (n+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero n)
      exact (ne_of_lt hlt) hnorm

/-- The real Gaussian binomial coefficient. -/
def qGaussR (ρ : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | m+1, j+1 => qGaussR ρ m j + ρ^(j+1) * qGaussR ρ m (j+1)

@[simp] theorem qGaussR_zero_zero (ρ : ℝ) : qGaussR ρ 0 0 = 1 := rfl
@[simp] theorem qGaussR_zero_succ (ρ : ℝ) (j : ℕ) : qGaussR ρ 0 (j+1) = 0 := rfl
@[simp] theorem qGaussR_succ_zero (ρ : ℝ) (m : ℕ) : qGaussR ρ (m+1) 0 = 1 := rfl
@[simp] theorem qGaussR_succ_succ (ρ : ℝ) (m j : ℕ) :
    qGaussR ρ (m+1) (j+1) = qGaussR ρ m j + ρ^(j+1) * qGaussR ρ m (j+1) := rfl

/-- `qGauss` of a real number is the coercion of `qGaussR`. -/
theorem qGauss_ofReal (ρ : ℝ) (M j : ℕ) :
    qGauss (ρ : ℂ) M j = (qGaussR ρ M j : ℂ) := by
  induction M generalizing j with
  | zero =>
    cases j with
    | zero => simp [qGauss]
    | succ j => simp [qGauss]
  | succ M ih =>
    cases j with
    | zero => simp [qGauss]
    | succ j =>
      rw [qGauss_pascal, ih j, ih (j+1), qGaussR_succ_succ]
      push_cast
      ring

/-- The real Gaussian binomial coefficient is nonnegative. -/
theorem qGaussR_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) : ∀ M j, 0 ≤ qGaussR ρ M j := by
  intro M
  induction M with
  | zero =>
    intro j
    cases j with
    | zero => simp
    | succ j => simp
  | succ M ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [qGaussR_succ_succ]
      apply add_nonneg
      · exact ih j
      · exact mul_nonneg (pow_nonneg hρ _) (ih (j+1))

/-- Lemma 31 (first part): the Gaussian polynomial is bounded by its real version. -/
theorem qGauss_abs_bound (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∀ M j, j ≤ M → ‖qGauss Q M j‖ ≤ qGaussR ‖Q‖ M j := by
  intro M
  induction M with
  | zero =>
    intro j hj
    rcases j with _ | j
    · simp [qGauss]
    · simp [qGauss]
  | succ M ih =>
    intro j hj
    rcases j with _ | j
    · simp [qGauss]
    · rw [qGauss_pascal]
      have hj1 : j ≤ M := by omega
      have h1 : ‖qGauss Q M j‖ ≤ qGaussR ‖Q‖ M j := ih j hj1
      by_cases hj2 : j+1 ≤ M
      · have h2 : ‖qGauss Q M (j+1)‖ ≤ qGaussR ‖Q‖ M (j+1) := ih (j+1) hj2
        calc
          ‖qGauss Q M j + Q^(j+1) * qGauss Q M (j+1)‖
              ≤ ‖qGauss Q M j‖ + ‖Q^(j+1) * qGauss Q M (j+1)‖ := norm_add_le _ _
          _ = ‖qGauss Q M j‖ + ‖Q‖^(j+1) * ‖qGauss Q M (j+1)‖ := by rw [norm_mul, norm_pow]
          _ ≤ qGaussR ‖Q‖ M j + ‖Q‖^(j+1) * qGaussR ‖Q‖ M (j+1) := by
            apply add_le_add h1
            exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg Q) _)
          _ = qGaussR ‖Q‖ (M+1) (j+1) := by rfl
      · have hzero : qGauss Q M (j+1) = 0 :=
          qGauss_eq_zero_of_lt Q M (j+1) (by omega)
        rw [hzero, mul_zero, add_zero]
        show ‖qGauss Q M j‖ ≤ qGaussR ‖Q‖ M j + ‖Q‖^(j+1) * qGaussR ‖Q‖ M (j+1)
        have h3 : 0 ≤ ‖Q‖^(j+1) * qGaussR ‖Q‖ M (j+1) :=
          mul_nonneg (pow_nonneg (norm_nonneg Q) _)
            (qGaussR_nonneg ‖Q‖ (norm_nonneg Q) M (j+1))
        linarith

/-- The finite q-Pochhammer symbol as a product. -/
theorem qPochhammer_eq_prod_range {R : Type*} [CommRing R] (Q : R) (M : ℕ) :
    RNotesQseries.qPochhammer Q M = ∏ k ∈ Finset.range M, (1 - Q^(k+1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [RNotesQseries.qPochhammer_succ, ih, Finset.prod_range_succ]

/-- The real finite q-Pochhammer symbol is nonzero for `0 ≤ ρ < 1`. -/
theorem qPochhammer_ne_zero_of_lt_one (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    RNotesQseries.qPochhammer ρ n ≠ 0 := by
  rw [qPochhammer_eq_prod_range]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
  intro h
  have h' : ρ^(k+1) = 1 := (sub_eq_zero.mp h).symm
  rw [h'] at hk1
  linarith

/-- Splitting the finite q-Pochhammer symbol at `M-j`. -/
theorem qPochhammer_ratio {R : Type*} [CommRing R] (Q : R) (M j : ℕ) (hj : j ≤ M) :
    RNotesQseries.qPochhammer Q M = RNotesQseries.qPochhammer Q (M-j) *
      ∏ k ∈ Finset.range j, (1 - Q^(M-j+k+1)) := by
  rw [qPochhammer_eq_prod_range, qPochhammer_eq_prod_range]
  have hM : M = (M-j) + j := by omega
  conv_lhs => rw [hM]
  rw [Finset.prod_range_add]

/-- Product formula for the real Gaussian binomial coefficient. -/
theorem qGaussR_mul_qPoch (ρ : ℝ) (M j : ℕ) (hj : j ≤ M) :
    qGaussR ρ M j * RNotesQseries.qPochhammer ρ j *
      RNotesQseries.qPochhammer ρ (M-j) = RNotesQseries.qPochhammer ρ M := by
  have h := qGauss_mul_qPoch (ρ : ℂ) M j hj
  rw [qGauss_ofReal] at h
  have hp : ∀ n, RNotesQseries.qPochhammer (ρ : ℂ) n =
      ((RNotesQseries.qPochhammer ρ n : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [RNotesQseries.qPochhammer_succ, RNotesQseries.qPochhammer_succ, ih]
      push_cast
      ring
  rw [hp j, hp (M-j), hp M] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- The real Gaussian binomial coefficient in product form. -/
theorem qGaussR_prod (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M j : ℕ) (hj : j ≤ M) :
    qGaussR ρ M j = ∏ k ∈ Finset.range j, (1 - ρ^(M-j+k+1)) / (1 - ρ^(k+1)) := by
  have h := qGaussR_mul_qPoch ρ M j hj
  rw [qPochhammer_ratio ρ M j hj] at h
  have hne : RNotesQseries.qPochhammer ρ (M-j) ≠ 0 :=
    qPochhammer_ne_zero_of_lt_one ρ hρ0 hρ1 (M-j)
  have h2 : qGaussR ρ M j * RNotesQseries.qPochhammer ρ j =
      ∏ k ∈ Finset.range j, (1 - ρ^(M-j+k+1)) := by
    have h' : (qGaussR ρ M j * RNotesQseries.qPochhammer ρ j) *
        RNotesQseries.qPochhammer ρ (M-j) =
        (∏ k ∈ Finset.range j, (1 - ρ^(M-j+k+1))) *
        RNotesQseries.qPochhammer ρ (M-j) := by
      rw [h]
      ring
    exact mul_right_cancel₀ hne h'
  have hne' : (∏ k ∈ Finset.range j, (1 - ρ^(k+1))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
    exact sub_ne_zero.mpr hk1.ne'
  rw [Finset.prod_div_distrib, ← h2, qPochhammer_eq_prod_range,
    mul_div_cancel_right₀ _ hne']

/-- Lemma 31 (second part): the real Gaussian binomial coefficient is bounded
by the reciprocal of the real q-Pochhammer symbol. -/
theorem qGaussR_le_reciprocal (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ M j, j ≤ M → qGaussR ρ M j ≤ 1 / ∏ k ∈ Finset.range j, (1 - ρ^(k+1)) := by
  intro M j hj
  rw [qGaussR_prod ρ hρ0 hρ1 M j hj]
  calc
    ∏ k ∈ Finset.range j, (1 - ρ^(M-j+k+1)) / (1 - ρ^(k+1))
        ≤ ∏ k ∈ Finset.range j, 1 / (1 - ρ^(k+1)) := by
      apply Finset.prod_le_prod
      · intro k hk
        have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
        have hk2 : ρ^(M-j+k+1) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
        exact div_nonneg (by linarith) (by linarith)
      · intro k hk
        have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
        have hk1' : ρ^(M-j+k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
        apply div_le_div_of_nonneg_right _ (by linarith)
        have hpow : 0 ≤ ρ^(M-j+k+1) := pow_nonneg hρ0 _
        linarith
    _ = 1 / ∏ k ∈ Finset.range j, (1 - ρ^(k+1)) := by
      rw [Finset.prod_div_distrib]
      simp

/-- Lemma 31 (starred version): the starred Gaussian polynomial is bounded by
the reciprocal of the real q-Pochhammer symbol. -/
theorem qGaussStar_abs_bound (Q : ℂ) (hQ : ‖Q‖ < 1) (M : ℤ) (j : ℕ) :
    ‖qGaussStar Q M j‖ ≤ 1 / ∏ k ∈ Finset.range j, (1 - ‖Q‖^(k+1)) := by
  by_cases hM : 0 ≤ M
  · have hM' : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM
    rw [← hM', qGaussStar_of_nonneg Q M.toNat j]
    by_cases hj : j ≤ M.toNat
    · exact le_trans (qGauss_abs_bound Q hQ M.toNat j hj)
        (qGaussR_le_reciprocal ‖Q‖ (norm_nonneg Q) hQ M.toNat j hj)
    · rw [qGauss_eq_zero_of_lt Q M.toNat j (by omega)]
      simp only [norm_zero]
      apply div_nonneg zero_le_one
      apply Finset.prod_nonneg
      intro k hk
      have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
      linarith
  · rw [qGaussStar]
    rw [dif_neg hM]
    by_cases h : M = -1 ∧ j = 0
    · rw [if_pos h]
      have hj0 : j = 0 := h.2
      subst hj0
      simp
    · rw [if_neg h]
      simp only [norm_zero]
      apply div_nonneg zero_le_one
      apply Finset.prod_nonneg
      intro k hk
      have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
      linarith

/-- The coefficient `cN` is bounded by the reciprocal of the product of the
three real q-Pochhammer symbols. -/
theorem cN_abs_bound (Q : ℂ) (hQ : ‖Q‖ < 1) (N s t u : ℕ) :
    ‖cN Q N s t u‖ ≤ 1 / ((∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) *
      (∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1))) *
      (∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1)))) := by
  unfold cN
  rw [norm_mul, norm_mul]
  have h1 := qGaussStar_abs_bound Q hQ ((N : ℤ) + 1 - (s : ℤ) - (t : ℤ) - (u : ℤ)) u
  have h2 := qGaussStar_abs_bound Q hQ ((((N + 1) / 2 : ℕ) : ℤ) - (t : ℤ) - (u : ℤ)) s
  have h3 := qGaussStar_abs_bound Q hQ (((N / 2 : ℕ) : ℤ) - (s : ℤ) - (u : ℤ)) t
  have hp1 : 0 ≤ 1 / ∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1)) := by
    apply div_nonneg zero_le_one
    apply Finset.prod_nonneg
    intro k hk
    have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
    linarith
  have hp2 : 0 ≤ 1 / ∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1)) := by
    apply div_nonneg zero_le_one
    apply Finset.prod_nonneg
    intro k hk
    have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
    linarith
  have hp3 : 0 ≤ 1 / ∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1)) := by
    apply div_nonneg zero_le_one
    apply Finset.prod_nonneg
    intro k hk
    have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
    linarith
  calc
    ‖qGaussStar Q ((N : ℤ) + 1 - (s : ℤ) - (t : ℤ) - (u : ℤ)) u‖ *
      ‖qGaussStar Q ((((N + 1) / 2 : ℕ) : ℤ) - (t : ℤ) - (u : ℤ)) s‖ *
      ‖qGaussStar Q (((N / 2 : ℕ) : ℤ) - (s : ℤ) - (u : ℤ)) t‖
        ≤ (1 / ∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1))) *
          (1 / ∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) *
          (1 / ∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1))) := by
      apply mul_le_mul
      · exact mul_le_mul h1 h2 (norm_nonneg _) hp1
      · exact h3
      · exact norm_nonneg _
      · positivity
    _ = 1 / ((∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) *
      (∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1))) *
      (∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1)))) := by
      have hs : (∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k hk
        have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
        linarith
      have ht : (∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k hk
        have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
        linarith
      have hu : (∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k hk
        have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
        linarith
      field_simp

/-- The complex finite q-Pochhammer symbol is nonzero for `‖Q‖ < 1`. -/
theorem qPochhammer_ne_zero_of_norm_lt_one (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    RNotesQseries.qPochhammer Q n ≠ 0 := by
  rw [qPochhammer_eq_prod_range]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hk1 : ‖Q^(k+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
  intro h
  have h' : Q^(k+1) = 1 := (sub_eq_zero.mp h).symm
  rw [h'] at hk1
  norm_num at hk1

/-- Lemma 32: the Gaussian polynomial tends to the reciprocal of the
q-Pochhammer symbol. -/
theorem qGauss_tendsto (Q : ℂ) (hQ : ‖Q‖ < 1) (j : ℕ) :
    Tendsto (fun M : ℕ => qGauss Q M j) atTop
      (𝓝 (1 / RNotesQseries.qPochhammer Q j)) := by
  have hE : Tendsto (fun n : ℕ => RNotesQseries.qPochhammer Q n) atTop
      (𝓝 (RNotes.qPochhammerInfinity Q Q)) := by
    simpa [RNotes.Upstream.finiteQPoch, RNotesQseries.qPoch_q_eq_qPochhammer]
      using RNotes.tendsto_finiteQPoch_atTop Q Q hQ
  have hnum : Tendsto (fun M : ℕ => RNotesQseries.qPochhammer Q M) atTop
      (𝓝 (RNotes.qPochhammerInfinity Q Q)) := hE
  have hden : Tendsto (fun M : ℕ => RNotesQseries.qPochhammer Q j *
      RNotesQseries.qPochhammer Q (M-j)) atTop
      (𝓝 (RNotesQseries.qPochhammer Q j * RNotes.qPochhammerInfinity Q Q)) := by
    apply Tendsto.mul tendsto_const_nhds
    exact hE.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b+j, fun n hn => by omega⟩)
  have hden_ne : RNotesQseries.qPochhammer Q j * RNotes.qPochhammerInfinity Q Q ≠ 0 := by
    apply mul_ne_zero
    · exact qPochhammer_ne_zero_of_norm_lt_one Q hQ j
    · exact (qPoch_inf_ne_zero Q hQ).1
  have hratio := hnum.div hden hden_ne
  have hval : RNotes.qPochhammerInfinity Q Q /
      (RNotesQseries.qPochhammer Q j * RNotes.qPochhammerInfinity Q Q) =
      1 / RNotesQseries.qPochhammer Q j := by
    have h1 : RNotesQseries.qPochhammer Q j ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one Q hQ j
    have h2 : RNotes.qPochhammerInfinity Q Q ≠ 0 := (qPoch_inf_ne_zero Q hQ).1
    field_simp
  rw [hval] at hratio
  refine hratio.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨j, fun M hM => hM⟩] with M hM
  change RNotesQseries.qPochhammer Q M /
      (RNotesQseries.qPochhammer Q j * RNotesQseries.qPochhammer Q (M-j)) = qGauss Q M j
  have h := qGauss_mul_qPoch Q M j hM
  have hne : RNotesQseries.qPochhammer Q j *
      RNotesQseries.qPochhammer Q (M-j) ≠ 0 :=
    mul_ne_zero (qPochhammer_ne_zero_of_norm_lt_one Q hQ j)
      (qPochhammer_ne_zero_of_norm_lt_one Q hQ (M-j))
  rw [div_eq_iff hne, ← mul_assoc]
  exact h.symm

/-- Lemma 33: a quadratic lower bound for `E`. -/
theorem E_quadratic_lower_bound (s t u : ℕ) :
    s*s + t*t + 2*u*u ≤ 2 * E s t u := by
  have h : 2 * Delta (s+t) = (s+t)*(s+t+1) := two_Delta (s+t)
  unfold E
  nlinarith [h, Nat.zero_le s, Nat.zero_le t, Nat.zero_le u]

/-- The one-dimensional Gaussian series is summable. -/
theorem summable_gaussTerm (a ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun s : ℕ => a^s * ρ^(s*s/2) / RNotesQseries.qPochhammer ρ s) := by
  have hρs : Tendsto (fun s : ℕ => ρ^s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have htend : Tendsto (fun s : ℕ => |a| * ρ^s / (1 - ρ^s)) atTop (𝓝 0) := by
    have hden : Tendsto (fun s : ℕ => 1 - ρ^s) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hρs
    have hnum : Tendsto (fun s : ℕ => |a| * ρ^s) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hρs
    have h := hnum.div hden (by norm_num)
    convert h using 1
    · ext s
      rfl
    · norm_num
  have hev : ∀ᶠ s in atTop, |a| * ρ^s / (1 - ρ^s) ≤ 1/2 :=
    htend.eventually_le_const (by norm_num)
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with s hs hs1
  show ‖a^(s+1) * ρ^((s+1)*(s+1)/2) / RNotesQseries.qPochhammer ρ (s+1)‖
      ≤ 1/2 * ‖a^s * ρ^(s*s/2) / RNotesQseries.qPochhammer ρ s‖
  have hqpos : 0 < RNotesQseries.qPochhammer ρ s := by
    rw [qPochhammer_eq_prod_range]
    apply Finset.prod_pos
    intro k hk
    have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
    linarith
  have hpow : ρ^((s+1)*(s+1)/2) ≤ ρ^s * ρ^(s*s/2) := by
    rw [← pow_add]
    apply pow_le_pow_of_le_one hρ0 hρ1.le
    have h1 : 2 * (s + s*s/2) ≤ (s+1)*(s+1) := by
      have h2 : 2 * (s*s/2) ≤ s*s := Nat.mul_div_le (s*s) 2
      nlinarith
    omega
  have hρs1 : ρ^s < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have hD : 0 < 1 - ρ^(s+1) := by
    have : ρ^(s+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero s)
    linarith
  have hden : 1 - ρ^s ≤ 1 - ρ^(s+1) := by
    have : ρ^(s+1) ≤ ρ^s := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
    linarith
  have h7 : |a| * ρ^s ≤ 1/2 * (1 - ρ^s) := by
    rw [div_le_iff₀ (by linarith)] at hs
    linarith
  have h6 : |a| * ρ^s ≤ 1/2 * (1 - ρ^(s+1)) := by linarith
  have hX : 0 ≤ |a|^s * ρ^(s*s/2) := by positivity
  have hsucc : RNotesQseries.qPochhammer ρ (s+1)
      = RNotesQseries.qPochhammer ρ s * (1 - ρ^(s+1)) :=
    RNotesQseries.qPochhammer_succ ρ s
  have hL : ‖a^(s+1) * ρ^((s+1)*(s+1)/2) / RNotesQseries.qPochhammer ρ (s+1)‖
      = |a|^(s+1) * ρ^((s+1)*(s+1)/2)
          / (RNotesQseries.qPochhammer ρ s * (1 - ρ^(s+1))) := by
    rw [hsucc]
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hρ0,
      abs_of_pos hqpos, abs_of_pos hD]
  have hR : ‖a^s * ρ^(s*s/2) / RNotesQseries.qPochhammer ρ s‖
      = |a|^s * ρ^(s*s/2) / RNotesQseries.qPochhammer ρ s := by
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hρ0,
      abs_of_pos hqpos]
  rw [hL, hR]
  have hPD : 0 < RNotesQseries.qPochhammer ρ s * (1 - ρ^(s+1)) := mul_pos hqpos hD
  calc |a|^(s+1) * ρ^((s+1)*(s+1)/2)
          / (RNotesQseries.qPochhammer ρ s * (1 - ρ^(s+1)))
        ≤ |a|^(s+1) * (ρ^s * ρ^(s*s/2))
          / (RNotesQseries.qPochhammer ρ s * (1 - ρ^(s+1))) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) hPD.le
    _ = (|a| * ρ^s) * (|a|^s * ρ^(s*s/2))
          / (RNotesQseries.qPochhammer ρ s * (1 - ρ^(s+1))) := by ring
    _ ≤ (1/2 * (1 - ρ^(s+1))) * (|a|^s * ρ^(s*s/2))
          / (RNotesQseries.qPochhammer ρ s * (1 - ρ^(s+1))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h6 hX) hPD.le
    _ = 1/2 * (|a|^s * ρ^(s*s/2) / RNotesQseries.qPochhammer ρ s) := by
          rw [show (1/2 * (1 - ρ^(s+1))) * (|a|^s * ρ^(s*s/2))
                = (1/2 * (|a|^s * ρ^(s*s/2))) * (1 - ρ^(s+1)) by ring,
              mul_div_mul_right _ _ hD.ne', mul_div_assoc]

/-- The one-dimensional Gaussian summand. -/
noncomputable def gaussTerm (c ρ : ℝ) (n : ℕ) : ℝ :=
  c^n * ρ^(n*n/2) / RNotesQseries.qPochhammer ρ n

theorem gaussTerm_nonneg (c ρ : ℝ) (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    0 ≤ gaussTerm c ρ n := by
  unfold gaussTerm
  apply div_nonneg
  · positivity
  · rw [qPochhammer_eq_prod_range]
    apply Finset.prod_nonneg
    intro k hk
    have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
    linarith

/-- Lemma 34 (product form): the three one-dimensional Gaussian series are
simultaneously summable. -/
theorem summable_gaussTerm3 (a b lam ρ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ lam)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun p : ℕ × ℕ × ℕ =>
      gaussTerm a ρ p.1 * gaussTerm b ρ p.2.1 * gaussTerm lam ρ p.2.2) := by
  have hA : Summable (gaussTerm a ρ) := summable_gaussTerm a ρ hρ0 hρ1
  have hB : Summable (gaussTerm b ρ) := summable_gaussTerm b ρ hρ0 hρ1
  have hL : Summable (gaussTerm lam ρ) := summable_gaussTerm lam ρ hρ0 hρ1
  have hinner : Summable (fun p : ℕ × ℕ => gaussTerm b ρ p.1 * gaussTerm lam ρ p.2) := by
    rw [summable_prod_of_nonneg
      (f := fun p : ℕ × ℕ => gaussTerm b ρ p.1 * gaussTerm lam ρ p.2)
      (fun p => mul_nonneg (gaussTerm_nonneg b ρ hb hρ0 hρ1 p.1)
        (gaussTerm_nonneg lam ρ hl hρ0 hρ1 p.2))]
    constructor
    · intro i
      exact hL.mul_left (gaussTerm b ρ i)
    · have hout : (fun i : ℕ => ∑' j : ℕ, gaussTerm b ρ i * gaussTerm lam ρ j)
          = fun i => gaussTerm b ρ i * (∑' j : ℕ, gaussTerm lam ρ j) := by
        funext i
        rw [tsum_mul_left]
      rw [hout]
      exact hB.mul_right _
  have houter : Summable (fun p : ℕ × (ℕ × ℕ) =>
      gaussTerm a ρ p.1 * (gaussTerm b ρ p.2.1 * gaussTerm lam ρ p.2.2)) := by
    rw [summable_prod_of_nonneg
      (f := fun p : ℕ × (ℕ × ℕ) =>
        gaussTerm a ρ p.1 * (gaussTerm b ρ p.2.1 * gaussTerm lam ρ p.2.2))
      (fun p => mul_nonneg (gaussTerm_nonneg a ρ ha hρ0 hρ1 p.1)
        (mul_nonneg (gaussTerm_nonneg b ρ hb hρ0 hρ1 p.2.1)
          (gaussTerm_nonneg lam ρ hl hρ0 hρ1 p.2.2)))]
    constructor
    · intro i
      exact hinner.mul_left (gaussTerm a ρ i)
    · have hout : (fun i : ℕ =>
            ∑' p : ℕ × ℕ, gaussTerm a ρ i * (gaussTerm b ρ p.1 * gaussTerm lam ρ p.2))
          = fun i => gaussTerm a ρ i *
              (∑' p : ℕ × ℕ, gaussTerm b ρ p.1 * gaussTerm lam ρ p.2) := by
        funext i
        rw [tsum_mul_left]
      rw [hout]
      exact hA.mul_right _
  simpa only [mul_assoc] using houter

/-- Lemma 33 (integral form): the exponent `E` dominates the three half-squares. -/
theorem E_ge_half_squares (s t u : ℕ) :
    s*s/2 + t*t/2 + u*u/2 ≤ E s t u := by
  have h := E_quadratic_lower_bound s t u
  have hss : 2 * (s*s/2) ≤ s*s := Nat.mul_div_le _ _
  have htt : 2 * (t*t/2) ≤ t*t := Nat.mul_div_le _ _
  have huu : 2 * (u*u/2) ≤ 2*(u*u) := by
    have : 2 * (u*u/2) ≤ u*u := Nat.mul_div_le _ _
    omega
  have h2 : 2 * (s*s/2 + t*t/2 + u*u/2) ≤ 2 * E s t u := by
    nlinarith [h, hss, htt, huu]
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

/-- Lemma 34: the three-dimensional majorant is summable. -/
theorem summable_majorant3 (a b lam : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun p : ℕ × ℕ × ℕ =>
      ‖a‖^p.1 * ‖b‖^p.2.1 * ‖lam‖^p.2.2 * ρ^(E p.1 p.2.1 p.2.2) /
        ((∏ k ∈ Finset.range p.1, (1 - ρ^(k+1))) *
         (∏ k ∈ Finset.range p.2.1, (1 - ρ^(k+1))) *
         (∏ k ∈ Finset.range p.2.2, (1 - ρ^(k+1))))) := by
  have hsum : Summable (fun p : ℕ × ℕ × ℕ =>
      gaussTerm ‖a‖ ρ p.1 * gaussTerm ‖b‖ ρ p.2.1 * gaussTerm ‖lam‖ ρ p.2.2) :=
    summable_gaussTerm3 ‖a‖ ‖b‖ ‖lam‖ ρ (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hρ0 hρ1
  refine hsum.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · -- nonnegativity of the majorant
    apply div_nonneg
    · positivity
    · apply mul_nonneg (mul_nonneg ?_ ?_) ?_
      · apply Finset.prod_nonneg
        intro k hk
        have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
        linarith
      · apply Finset.prod_nonneg
        intro k hk
        have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
        linarith
      · apply Finset.prod_nonneg
        intro k hk
        have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
        linarith
  · -- pointwise bound
    obtain ⟨s,t,u⟩ := p
    have hPs : 0 < ∏ k ∈ Finset.range s, (1 - ρ^(k+1)) := by
      apply Finset.prod_pos
      intro k hk
      have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
      linarith
    have hPt : 0 < ∏ k ∈ Finset.range t, (1 - ρ^(k+1)) := by
      apply Finset.prod_pos
      intro k hk
      have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
      linarith
    have hPu : 0 < ∏ k ∈ Finset.range u, (1 - ρ^(k+1)) := by
      apply Finset.prod_pos
      intro k hk
      have hk1 : ρ^(k+1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
      linarith
    have hP : 0 < (∏ k ∈ Finset.range s, (1 - ρ^(k+1))) *
        (∏ k ∈ Finset.range t, (1 - ρ^(k+1))) *
        (∏ k ∈ Finset.range u, (1 - ρ^(k+1))) := mul_pos (mul_pos hPs hPt) hPu
    have hnum : 0 ≤ ‖a‖^s * ‖b‖^t * ‖lam‖^u := by positivity
    have hR : gaussTerm ‖a‖ ρ s * gaussTerm ‖b‖ ρ t * gaussTerm ‖lam‖ ρ u
        = ‖a‖^s * ‖b‖^t * ‖lam‖^u * (ρ^(s*s/2) * ρ^(t*t/2) * ρ^(u*u/2)) /
          ((∏ k ∈ Finset.range s, (1 - ρ^(k+1))) *
           (∏ k ∈ Finset.range t, (1 - ρ^(k+1))) *
           (∏ k ∈ Finset.range u, (1 - ρ^(k+1)))) := by
      unfold gaussTerm
      rw [qPochhammer_eq_prod_range, qPochhammer_eq_prod_range, qPochhammer_eq_prod_range]
      field_simp
    rw [hR]
    apply div_le_div_of_nonneg_right _ hP.le
    apply mul_le_mul_of_nonneg_left _ hnum
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hρ0 hρ1.le (E_ge_half_squares s t u)

/-- The `N`-th summand of `Pfin`, extended by zero to all of `ℕ³`. -/
noncomputable def Pterm (Q a b lam : ℂ) (N : ℕ) (p : ℕ × ℕ × ℕ) : ℂ :=
  if p.1 + p.2.1 + p.2.2 ≤ (N+1)/2 then
    a^p.1 * b^p.2.1 * lam^p.2.2 * Q^(E p.1 p.2.1 p.2.2) * cN Q N p.1 p.2.1 p.2.2
  else 0

/-- The limiting summand of `Pfin`. -/
noncomputable def PinfTerm (Q a b lam : ℂ) (p : ℕ × ℕ × ℕ) : ℂ :=
  a^p.1 * b^p.2.1 * lam^p.2.2 * Q^(E p.1 p.2.1 p.2.2) /
    (RNotesQseries.qPochhammer Q p.1 *
     RNotesQseries.qPochhammer Q p.2.1 *
     RNotesQseries.qPochhammer Q p.2.2)

/-- The infinite Hirschhorn series `P_∞(a,b,λ;Q)`. -/
noncomputable def Pinf (Q a b lam : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ × ℕ, PinfTerm Q a b lam p

theorem Pfin_eq_prod_sum (Q a b lam : ℂ) (N : ℕ) :
    Pfin Q a b lam N =
      ∑ p ∈ (Finset.range ((N+1)/2 + 1)) ×ˢ
        ((Finset.range ((N+1)/2 + 1)) ×ˢ (Finset.range ((N+1)/2 + 1))),
          Pterm Q a b lam N p := by
  rw [Pfin]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  rfl

theorem Pfin_eq_tsum (Q a b lam : ℂ) (N : ℕ) :
    Pfin Q a b lam N = ∑' p : ℕ × ℕ × ℕ, Pterm Q a b lam N p := by
  rw [Pfin_eq_prod_sum, tsum_eq_sum]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  simp only [Pterm]
  rw [if_neg (by omega)]

/-- A `qGaussStar` with argument tending to `+∞` in `ℤ` tends to the
reciprocal q-Pochhammer symbol. -/
theorem qGaussStar_tendsto_of_tendsto (Q : ℂ) (hQ : ‖Q‖ < 1) (M : ℕ → ℤ)
    (hM : Tendsto M atTop atTop) (j : ℕ) :
    Tendsto (fun N => qGaussStar Q (M N) j) atTop (𝓝 (1 / RNotesQseries.qPochhammer Q j)) := by
  have hev : ∀ᶠ N in atTop, 0 ≤ M N := hM.eventually (eventually_ge_atTop 0)
  have hnat : Tendsto (fun N => (M N).toNat) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hM.eventually (eventually_ge_atTop (b : ℤ)), hev] with N hN hN0
    rw [← Int.toNat_of_nonneg hN0] at hN
    exact_mod_cast hN
  have h := (qGauss_tendsto Q hQ j).comp hnat
  refine h.congr' ?_
  filter_upwards [hev] with N hN
  conv_rhs => rw [← Int.toNat_of_nonneg hN]
  exact (qGaussStar_of_nonneg Q (M N).toNat j).symm

theorem qGaussStar_N_tendsto (Q : ℂ) (hQ : ‖Q‖ < 1) (s t u j : ℕ) :
    Tendsto (fun N : ℕ => qGaussStar Q ((N : ℤ) + 1 - (s : ℤ) - (t : ℤ) - (u : ℤ)) j) atTop
      (𝓝 (1 / RNotesQseries.qPochhammer Q j)) := by
  have hM : Tendsto (fun N : ℕ => (N : ℤ) + 1 - (s : ℤ) - (t : ℤ) - (u : ℤ)) atTop atTop := by
    rw [tendsto_atTop]
    intro d
    filter_upwards [eventually_ge_atTop (d.toNat + s + t + u)] with N hN
    omega
  exact qGaussStar_tendsto_of_tendsto Q hQ _ hM j

theorem qGaussStar_half1_tendsto (Q : ℂ) (hQ : ‖Q‖ < 1) (s t u j : ℕ) :
    Tendsto (fun N : ℕ => qGaussStar Q ((((N+1)/2 : ℕ) : ℤ) - (t : ℤ) - (u : ℤ)) j) atTop
      (𝓝 (1 / RNotesQseries.qPochhammer Q j)) := by
  have hM : Tendsto (fun N : ℕ => (((N+1)/2 : ℕ) : ℤ) - (t : ℤ) - (u : ℤ)) atTop atTop := by
    rw [tendsto_atTop]
    intro d
    filter_upwards [eventually_ge_atTop (2 * (d.toNat + t + u))] with N hN
    have h2 : d.toNat + t + u ≤ (N+1)/2 := by omega
    omega
  exact qGaussStar_tendsto_of_tendsto Q hQ _ hM j

theorem qGaussStar_half2_tendsto (Q : ℂ) (hQ : ‖Q‖ < 1) (s t u j : ℕ) :
    Tendsto (fun N : ℕ => qGaussStar Q ((((N/2 : ℕ) : ℤ) - (s : ℤ) - (u : ℤ))) j) atTop
      (𝓝 (1 / RNotesQseries.qPochhammer Q j)) := by
  have hM : Tendsto (fun N : ℕ => (((N/2 : ℕ) : ℤ) - (s : ℤ) - (u : ℤ))) atTop atTop := by
    rw [tendsto_atTop]
    intro d
    filter_upwards [eventually_ge_atTop (2 * (d.toNat + s + u))] with N hN
    omega
  exact qGaussStar_tendsto_of_tendsto Q hQ _ hM j

/-- The coefficient `cN` tends to the product of the three reciprocal
q-Pochhammer symbols. -/
theorem cN_tendsto (Q : ℂ) (hQ : ‖Q‖ < 1) (s t u : ℕ) :
    Tendsto (fun N : ℕ => cN Q N s t u) atTop
      (𝓝 (1 / (RNotesQseries.qPochhammer Q u * RNotesQseries.qPochhammer Q s * RNotesQseries.qPochhammer Q t))) := by
  have h1 := qGaussStar_N_tendsto Q hQ s t u u
  have h2 := qGaussStar_half1_tendsto Q hQ s t u s
  have h3 := qGaussStar_half2_tendsto Q hQ s t u t
  have h := (h1.mul h2).mul h3
  have hlim : (1 / RNotesQseries.qPochhammer Q u) * (1 / RNotesQseries.qPochhammer Q s) * (1 / RNotesQseries.qPochhammer Q t)
      = 1 / (RNotesQseries.qPochhammer Q u * RNotesQseries.qPochhammer Q s * RNotesQseries.qPochhammer Q t) := by
    field_simp
  rw [hlim] at h
  simpa only [cN] using h

/-- Lemma 35 (pointwise): the `N`-th summand tends to the limiting summand. -/
theorem Pterm_tendsto (Q a b lam : ℂ) (hQ : ‖Q‖ < 1) (p : ℕ × ℕ × ℕ) :
    Tendsto (fun N : ℕ => Pterm Q a b lam N p) atTop (𝓝 (PinfTerm Q a b lam p)) := by
  obtain ⟨s,t,u⟩ := p
  have hK : ∀ᶠ N in atTop, s + t + u ≤ (N+1)/2 :=
    eventually_atTop.mpr ⟨2*(s+t+u), fun N hN => by omega⟩
  have hc := cN_tendsto Q hQ s t u
  have hconst : Tendsto
      (fun N : ℕ => a^s * b^t * lam^u * Q^(E s t u) * cN Q N s t u) atTop
      (𝓝 (a^s * b^t * lam^u * Q^(E s t u) *
        (1 / (RNotesQseries.qPochhammer Q u *
          RNotesQseries.qPochhammer Q s * RNotesQseries.qPochhammer Q t)))) :=
    (tendsto_const_nhds (x := a^s * b^t * lam^u * Q^(E s t u))).mul hc
  have hlim : a^s * b^t * lam^u * Q^(E s t u) *
        (1 / (RNotesQseries.qPochhammer Q u *
          RNotesQseries.qPochhammer Q s * RNotesQseries.qPochhammer Q t))
      = PinfTerm Q a b lam (s,t,u) := by
    unfold PinfTerm
    have h1 := qPochhammer_ne_zero_of_norm_lt_one Q hQ s
    have h2 := qPochhammer_ne_zero_of_norm_lt_one Q hQ t
    have h3 := qPochhammer_ne_zero_of_norm_lt_one Q hQ u
    field_simp
  rw [hlim] at hconst
  refine hconst.congr' ?_
  filter_upwards [hK] with N hN
  rw [Pterm, if_pos hN]

/-- Lemma 35: `P_N` tends to `P_∞`. -/
theorem Pfin_tendsto_Pinf (Q a b lam : ℂ) (hQ : ‖Q‖ < 1) :
    Tendsto (fun N : ℕ => Pfin Q a b lam N) atTop (𝓝 (Pinf Q a b lam)) := by
  have hF : Summable (fun p : ℕ × ℕ × ℕ =>
      ‖a‖^p.1 * ‖b‖^p.2.1 * ‖lam‖^p.2.2 * ‖Q‖^(E p.1 p.2.1 p.2.2) /
        ((∏ k ∈ Finset.range p.1, (1 - ‖Q‖^(k+1))) *
         (∏ k ∈ Finset.range p.2.1, (1 - ‖Q‖^(k+1))) *
         (∏ k ∈ Finset.range p.2.2, (1 - ‖Q‖^(k+1))))) :=
    summable_majorant3 a b lam ‖Q‖ (norm_nonneg _) hQ
  have hpoint : ∀ p : ℕ × ℕ × ℕ,
      Tendsto (fun N : ℕ => Pterm Q a b lam N p) atTop (𝓝 (PinfTerm Q a b lam p)) :=
    fun p => Pterm_tendsto Q a b lam hQ p
  have hdom : ∀ᶠ N in atTop, ∀ p : ℕ × ℕ × ℕ,
      ‖Pterm Q a b lam N p‖ ≤
        ‖a‖^p.1 * ‖b‖^p.2.1 * ‖lam‖^p.2.2 * ‖Q‖^(E p.1 p.2.1 p.2.2) /
          ((∏ k ∈ Finset.range p.1, (1 - ‖Q‖^(k+1))) *
           (∏ k ∈ Finset.range p.2.1, (1 - ‖Q‖^(k+1))) *
           (∏ k ∈ Finset.range p.2.2, (1 - ‖Q‖^(k+1)))) := by
    filter_upwards with N
    intro p
    obtain ⟨s,t,u⟩ := p
    rw [Pterm]
    by_cases h : s+t+u ≤ (N+1)/2
    · rw [if_pos h]
      have hcN := cN_abs_bound Q hQ N s t u
      have hnorm : ‖a^s * b^t * lam^u * Q^(E s t u) * cN Q N s t u‖
          = ‖a‖^s * ‖b‖^t * ‖lam‖^u * ‖Q‖^(E s t u) * ‖cN Q N s t u‖ := by
        simp only [norm_mul, norm_pow]
      rw [hnorm]
      have hnum : 0 ≤ ‖a‖^s * ‖b‖^t * ‖lam‖^u * ‖Q‖^(E s t u) := by positivity
      calc ‖a‖^s * ‖b‖^t * ‖lam‖^u * ‖Q‖^(E s t u) * ‖cN Q N s t u‖
          ≤ ‖a‖^s * ‖b‖^t * ‖lam‖^u * ‖Q‖^(E s t u) *
              (1 / ((∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) *
                    (∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1))) *
                    (∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1))))) :=
            mul_le_mul_of_nonneg_left hcN hnum
        _ = ‖a‖^s * ‖b‖^t * ‖lam‖^u * ‖Q‖^(E s t u) /
              ((∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) *
               (∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1))) *
               (∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1)))) := by ring
    · rw [if_neg h]
      simp only [norm_zero]
      apply div_nonneg
      · positivity
      · apply mul_nonneg (mul_nonneg ?_ ?_) ?_
        · apply Finset.prod_nonneg
          intro k hk
          have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
          linarith
        · apply Finset.prod_nonneg
          intro k hk
          have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
          linarith
        · apply Finset.prod_nonneg
          intro k hk
          have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
          linarith
  have h := tendsto_tsum_of_dominated_convergence hF hpoint hdom
  simpa only [Pfin_eq_tsum, Pinf] using h

/-- The swap `(s,t,u) ↦ (t,s,u)` on `ℕ³`. -/
def swapST : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv p := by rcases p with ⟨s,t,u⟩; rfl
  right_inv p := by rcases p with ⟨s,t,u⟩; rfl

/-- Lemma 36: `P_∞` is symmetric in `a` and `b`. -/
theorem Pinf_swap (Q a b lam : ℂ) :
    Pinf Q a b lam = Pinf Q b a lam := by
  rw [Pinf, Pinf, ← swapST.tsum_eq (fun p => PinfTerm Q b a lam p)]
  apply tsum_congr
  intro p
  rcases p with ⟨s,t,u⟩
  change PinfTerm Q a b lam (s,t,u) = PinfTerm Q b a lam (t,s,u)
  unfold PinfTerm
  rw [E_swap]
  ring

/-- The `n`-th summand of Hirschhorn's series `G`. -/
noncomputable def Gterm (Q a b lam : ℂ) (n : ℕ) : ℂ :=
  Q^(n*(n+1)/2) * (∏ j ∈ Finset.range n, (a + lam * Q^j)) /
    (RNotesQseries.qPochhammer Q n * RNotesQseries.qPoch (-b*Q) Q n)

/-- Hirschhorn's series `G_Q(a,b,λ)`. -/
noncomputable def G (Q a b lam : ℂ) : ℂ :=
  ∑' n : ℕ, Gterm Q a b lam n

/-- The Gaussian majorant for `G`. -/
theorem summable_Gmajor (Q a lam : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (fun n : ℕ => (‖a‖ + ‖lam‖)^n * ‖Q‖^(n*(n+1)/2)) := by
  have hρ0 : 0 ≤ ‖Q‖ := norm_nonneg Q
  have h := summable_gaussTerm (‖a‖ + ‖lam‖) ‖Q‖ hρ0 hQ
  refine h.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · positivity
  · have hpow : ‖Q‖^(n*(n+1)/2) ≤ ‖Q‖^(n*n/2) := by
      apply pow_le_pow_of_le_one hρ0 hQ.le
      exact Nat.div_le_div_right (by nlinarith [Nat.zero_le n])
    have hqpos : 0 < RNotesQseries.qPochhammer ‖Q‖ n := by
      rw [qPochhammer_eq_prod_range]
      apply Finset.prod_pos
      intro k hk
      have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ hρ0 hQ (Nat.succ_ne_zero k)
      linarith
    have hqle : RNotesQseries.qPochhammer ‖Q‖ n ≤ 1 := by
      rw [qPochhammer_eq_prod_range]
      apply Finset.prod_le_one
      · intro k hk
        have hk1 : ‖Q‖^(k+1) ≤ 1 := pow_le_one₀ hρ0 hQ.le
        linarith
      · intro k hk
        have hk0 : 0 ≤ ‖Q‖^(k+1) := pow_nonneg hρ0 _
        linarith
    have hX : 0 ≤ (‖a‖ + ‖lam‖)^n * ‖Q‖^(n*n/2) :=
      mul_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) n) (pow_nonneg hρ0 _)
    calc (‖a‖ + ‖lam‖)^n * ‖Q‖^(n*(n+1)/2)
        ≤ (‖a‖ + ‖lam‖)^n * ‖Q‖^(n*n/2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (‖a‖ + ‖lam‖)^n * ‖Q‖^(n*n/2) / RNotesQseries.qPochhammer ‖Q‖ n := by
          rw [le_div_iff₀ hqpos]
          simpa using mul_le_of_le_one_right hX hqle

/-- A finite q-Pochhammer product is eventually bounded below by half the
norm of its nonzero infinite limit. -/
theorem exists_finiteQPoch_norm_lower (x q : ℂ) (hq : ‖q‖ < 1)
    (hne : RNotes.qPochhammerInfinity x q ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖RNotes.Upstream.finiteQPoch x q n‖ := by
  obtain ⟨C, hC0, hC⟩ := RNotes.exists_finiteQPoch_error_bound x q hq
  refine ⟨‖RNotes.qPochhammerInfinity x q‖ / 2, by positivity, ?_⟩
  have hsmall : ∀ᶠ n in atTop, C * ‖q‖^n ≤ ‖RNotes.qPochhammerInfinity x q‖ / 2 := by
    have ht : Tendsto (fun n : ℕ => C * ‖q‖^n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    exact ht.eventually_le_const (by positivity)
  filter_upwards [hsmall] with n hn
  have htri := norm_sub_norm_le (RNotes.qPochhammerInfinity x q)
    (RNotes.Upstream.finiteQPoch x q n)
  have hsym : ‖RNotes.qPochhammerInfinity x q - RNotes.Upstream.finiteQPoch x q n‖
      = ‖RNotes.Upstream.finiteQPoch x q n - RNotes.qPochhammerInfinity x q‖ :=
    norm_sub_rev _ _
  linarith [hC n, hn]

/-- Lemma 37: Hirschhorn's series `G` is absolutely summable. -/
theorem G_summable (Q a b lam : ℂ) (hQ : ‖Q‖ < 1)
    (hden : ∀ n : ℕ, 1 + b * Q^(n+1) ≠ 0) :
    Summable (fun n : ℕ => Gterm Q a b lam n) := by
  have hρ0 : 0 ≤ ‖Q‖ := norm_nonneg Q
  have hmajor : Summable (fun n : ℕ => (‖a‖ + ‖lam‖)^n * ‖Q‖^(n*(n+1)/2)) :=
    summable_Gmajor Q a lam hQ
  have hne1 : RNotes.qPochhammerInfinity Q Q ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero Q hQ
  obtain ⟨c1, hc1, hlow1⟩ := exists_finiteQPoch_norm_lower Q Q hQ hne1
  have hne2 : RNotes.qPochhammerInfinity (-b*Q) Q ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hQ
    · intro n
      rw [RNotes.qPochhammerFactor]
      intro h
      apply hden n
      have : 1 + b * Q ^ (n+1) = 1 - (-b * Q) * Q ^ n := by
        rw [pow_succ]; ring
      rw [this]; exact h
  obtain ⟨c2, hc2, hlow2⟩ := exists_finiteQPoch_norm_lower (-b*Q) Q hQ hne2
  have hlow : ∀ᶠ n in atTop,
      c1 ≤ ‖RNotesQseries.qPochhammer Q n‖ ∧
      c2 ≤ ‖RNotesQseries.qPoch (-b*Q) Q n‖ := by
    filter_upwards [hlow1, hlow2] with n h1 h2
    constructor
    · simpa [RNotesQseries.qPoch_q_eq_qPochhammer] using h1
    · simpa using h2
  refine (hmajor.mul_left (1/(c1*c2))).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlow] with n hn
  obtain ⟨h1, h2⟩ := hn
  have hprod : ‖∏ j ∈ Finset.range n, (a + lam * Q^j)‖ ≤ (‖a‖ + ‖lam‖)^n := by
    rw [norm_prod]
    calc ∏ j ∈ Finset.range n, ‖a + lam * Q^j‖
        ≤ ∏ j ∈ Finset.range n, (‖a‖ + ‖lam‖) := by
          apply Finset.prod_le_prod
          · intro j hj; positivity
          · intro j hj
            calc ‖a + lam * Q^j‖ ≤ ‖a‖ + ‖lam * Q^j‖ := norm_add_le _ _
              _ = ‖a‖ + ‖lam‖ * ‖Q‖^j := by rw [norm_mul, norm_pow]
              _ ≤ ‖a‖ + ‖lam‖ := by
                have hQj : ‖Q‖^j ≤ 1 := pow_le_one₀ hρ0 hQ.le
                nlinarith [norm_nonneg lam]
        _ = (‖a‖ + ‖lam‖)^n := by simp
  have hnorm : ‖Gterm Q a b lam n‖
      = ‖Q‖^(n*(n+1)/2) * ‖∏ j ∈ Finset.range n, (a + lam * Q^j)‖ /
        (‖RNotesQseries.qPochhammer Q n‖ *
         ‖RNotesQseries.qPoch (-b*Q) Q n‖) := by
    unfold Gterm
    rw [norm_div, norm_mul, norm_mul, norm_pow]
  rw [hnorm]
  have hDpos : 0 < ‖RNotesQseries.qPochhammer Q n‖ *
      ‖RNotesQseries.qPoch (-b*Q) Q n‖ :=
    mul_pos (lt_of_lt_of_le hc1 h1) (lt_of_lt_of_le hc2 h2)
  have hDge : c1 * c2 ≤ ‖RNotesQseries.qPochhammer Q n‖ *
      ‖RNotesQseries.qPoch (-b*Q) Q n‖ :=
    mul_le_mul h1 h2 hc2.le (le_trans hc1.le h1)
  have hA : 0 ≤ ‖Q‖^(n*(n+1)/2) * (‖a‖ + ‖lam‖)^n := by positivity
  calc ‖Q‖^(n*(n+1)/2) * ‖∏ j ∈ Finset.range n, (a + lam * Q^j)‖ /
        (‖RNotesQseries.qPochhammer Q n‖ *
         ‖RNotesQseries.qPoch (-b*Q) Q n‖)
      ≤ ‖Q‖^(n*(n+1)/2) * (‖a‖ + ‖lam‖)^n /
        (‖RNotesQseries.qPochhammer Q n‖ *
         ‖RNotesQseries.qPoch (-b*Q) Q n‖) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by positivity)) hDpos.le
    _ ≤ ‖Q‖^(n*(n+1)/2) * (‖a‖ + ‖lam‖)^n / (c1 * c2) :=
        div_le_div_of_nonneg_left hA (mul_pos hc1 hc2) hDge
    _ = (1/(c1*c2)) * ((‖a‖ + ‖lam‖)^n * ‖Q‖^(n*(n+1)/2)) := by ring

/-- Lemma 38: Euler's tail sum. -/
theorem euler_tail_sum (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    (∑' t : ℕ, Q^(t*(t+1)/2) * z^t / RNotesQseries.qPochhammer Q t)
      = RNotes.qPochhammerInfinity (-z*Q) Q := by
  rw [← RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product Q (-z*Q) hQ]
  rw [RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries]
  apply tsum_congr
  intro t
  rw [RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm]
  simp only [RNotes.Upstream.finiteQPoch, RNotesQseries.qPoch_q_eq_qPochhammer]
  have hsign : (-1 : ℂ)^t * (-z*Q)^t = z^t * Q^t := by
    rw [← mul_pow]
    have : (-1 : ℂ) * (-z*Q) = z*Q := by ring
    rw [this, mul_pow]
  rw [hsign]
  have hexp : t*(t+1)/2 = t + RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular t := by
    have htri : RNotesQseries.triangular t = t*(t+1)/2 := rfl
    rw [← htri, ← RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular_add t]
    omega
  rw [hexp, pow_add]
  ring

/-- The `u`-th summand of the finite q-binomial expansion. -/
def qBinTerm (Q a lam : ℂ) (n u : ℕ) : ℂ :=
  a^(n-u) * lam^u * Q^(u*(u-1)/2) * qGauss Q n u

@[simp] lemma qGauss_nat_zero (Q : ℂ) (n : ℕ) : qGauss Q n 0 = 1 := by
  cases n with
  | zero => simp
  | succ n => simp

@[simp] lemma qBinTerm_zero (Q a lam : ℂ) (n : ℕ) :
    qBinTerm Q a lam n 0 = a^n := by
  simp [qBinTerm]

lemma qBinTerm_eq_zero_of_lt (Q a lam : ℂ) {n u : ℕ} (h : n < u) :
    qBinTerm Q a lam n u = 0 := by
  simp [qBinTerm, qGauss_eq_zero_of_lt Q n u h]

lemma qGauss_pascal_alt (Q : ℂ) (n u : ℕ) (hu : u ≤ n) :
    qGauss Q (n+1) (u+1) = qGauss Q n (u+1) + Q^(n-u) * qGauss Q n u := by
  rw [qGauss_eq_gaussianBinom, qGauss_eq_gaussianBinom, qGauss_eq_gaussianBinom]
  rfl

lemma qBinTerm_succ_expand (Q a lam : ℂ) (n u : ℕ) (hu : u ≤ n) :
    qBinTerm Q a lam (n+1) (u+1) =
      a * qBinTerm Q a lam n (u+1) + lam * Q^n * qBinTerm Q a lam n u := by
  rcases Nat.lt_or_eq_of_le hu with hlt | heq
  · have hu' : u ≤ n := le_of_lt hlt
    unfold qBinTerm
    rw [qGauss_pascal_alt Q n u hu']
    simp only [Nat.succ_sub_one]
    have h1 : n + 1 - (u + 1) = n - u := by omega
    have h3 : (u + 1) * u / 2 = u * (u - 1) / 2 + u := by
      simpa using Nat.triangle_succ u
    have h4 : n - u = (n - (u + 1)) + 1 := by
      rw [Nat.sub_succ]
      exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt))).symm
    have ha : a ^ (n - u) = a ^ (n - (u + 1)) * a := by rw [h4, pow_succ]
    have hq : Q ^ n = Q ^ u * Q ^ (n - u) := by
      have : n = u + (n - u) := by omega
      conv_lhs => rw [this]
      rw [pow_add]
    rw [h1, h3, ha, hq, pow_add, pow_succ]
    ring
  · subst u
    unfold qBinTerm
    rw [qGauss_eq_zero_of_lt Q n (n+1) (by omega)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero,
      qGauss_self]
    have hq : Q ^ ((n + 1) * n / 2) = Q ^ (n * (n - 1) / 2) * Q ^ n := by
      rw [← pow_add]
      congr 1
      simpa using Nat.triangle_succ n
    rw [hq]
    ring

/-- Lemma 39: finite q-binomial linear product. -/
theorem finite_q_binomial_linear_product (Q a lam : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (a + lam * Q^j))
      = ∑ u ∈ Finset.range (n+1), qBinTerm Q a lam n u := by
  induction n with
  | zero => simp [qBinTerm]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [qBinTerm_zero]
    have hsum : (∑ u ∈ Finset.range (n+1), qBinTerm Q a lam (n+1) (u+1))
        = a * (∑ u ∈ Finset.range (n+1), qBinTerm Q a lam n (u+1))
          + lam * Q^n * (∑ u ∈ Finset.range (n+1), qBinTerm Q a lam n u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      exact qBinTerm_succ_expand Q a lam n u (by simpa using Finset.mem_range.mp hu)
    rw [hsum]
    have hT : (∑ u ∈ Finset.range (n+1), qBinTerm Q a lam n (u+1))
        = (∑ u ∈ Finset.range (n+1), qBinTerm Q a lam n u) - a^n := by
      have h := Finset.sum_range_succ' (fun v => qBinTerm Q a lam n v) (n+1)
      have hzero : qBinTerm Q a lam n (n+1) = 0 :=
        qBinTerm_eq_zero_of_lt Q a lam (by omega : n < n+1)
      have hS : (∑ x ∈ Finset.range (n+2), qBinTerm Q a lam n x)
          = (∑ x ∈ Finset.range (n+1), qBinTerm Q a lam n x) := by
        rw [Finset.sum_range_succ, hzero, add_zero]
      rw [hS, qBinTerm_zero] at h
      rw [h]
      ring
    rw [hT]
    have hap : a^(n+1) = a * a^n := by rw [pow_succ]; ring
    rw [hap]
    ring

/-- The `(s,u)`-part of the limiting summand, independent of `t`. -/
noncomputable def PinfCst (Q a lam : ℂ) (s u : ℕ) : ℂ :=
  a^s * lam^u * Q^(s*(s+1)/2 + s*u + u*u) /
    (RNotesQseries.qPochhammer Q s * RNotesQseries.qPochhammer Q u)

/-- Lemma 40a: the `t`-sum in `P_∞`. -/
theorem PinfTerm_tsum (Q a b lam : ℂ) (hQ : ‖Q‖ < 1) (s u : ℕ) :
    (∑' t : ℕ, PinfTerm Q a b lam (s,t,u)) = PinfCst Q a lam s u *
      RNotes.qPochhammerInfinity (-b * Q^(s+u+1)) Q := by
  have hterm : ∀ t, PinfTerm Q a b lam (s,t,u)
      = PinfCst Q a lam s u *
        (Q^(t*(t+1)/2) * (b * Q^(s+u))^t / RNotesQseries.qPochhammer Q t) := by
    intro t
    unfold PinfTerm PinfCst
    have hE : E s t u = s*(s+1)/2 + s*u + u*u + t*(t+1)/2 + t*(s+u) := by
      unfold E Delta
      have h1 := two_Delta (s+t)
      have h2 := two_Delta s
      have h3 := two_Delta t
      simp only [Delta] at h1 h2 h3
      nlinarith
    rw [hE]
    have hpow : Q ^ (s*(s+1)/2 + s*u + u*u + t*(t+1)/2 + t*(s+u))
        = Q^(s*(s+1)/2 + s*u + u*u) * Q^(t*(t+1)/2) * Q^(t*(s+u)) := by
      rw [show s*(s+1)/2 + s*u + u*u + t*(t+1)/2 + t*(s+u)
          = (s*(s+1)/2 + s*u + u*u) + t*(t+1)/2 + t*(s+u) by ring]
      rw [pow_add, pow_add]
    rw [hpow, mul_pow, ← pow_mul]
    ring
  calc
    (∑' t, PinfTerm Q a b lam (s,t,u))
        = ∑' t, PinfCst Q a lam s u *
            (Q^(t*(t+1)/2) * (b * Q^(s+u))^t / RNotesQseries.qPochhammer Q t) := by
            apply tsum_congr; intro t; exact hterm t
    _ = PinfCst Q a lam s u *
          (∑' t, Q^(t*(t+1)/2) * (b * Q^(s+u))^t / RNotesQseries.qPochhammer Q t) := by
            rw [tsum_mul_left]
    _ = PinfCst Q a lam s u * RNotes.qPochhammerInfinity (-b * Q^(s+u+1)) Q := by
            rw [euler_tail_sum Q (b * Q^(s+u)) hQ]
            congr 1
            ring

/-- The finite q-Pochhammer product is bounded below by the real product. -/
lemma norm_qPochhammer_ge (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 - ‖Q‖^(k+1))) ≤ ‖RNotesQseries.qPochhammer Q n‖ := by
  rw [qPochhammer_eq_prod_range, norm_prod]
  apply Finset.prod_le_prod
  · intro k hk
    have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
    linarith
  · intro k hk
    have h := norm_sub_norm_le (1 : ℂ) (Q^(k+1))
    simpa using h

/-- The limiting summand is summable. -/
theorem PinfTerm_summable (Q a b lam : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (fun p : ℕ × ℕ × ℕ => PinfTerm Q a b lam p) := by
  have hF : Summable (fun p : ℕ × ℕ × ℕ =>
      ‖a‖^p.1 * ‖b‖^p.2.1 * ‖lam‖^p.2.2 * ‖Q‖^(E p.1 p.2.1 p.2.2) /
        ((∏ k ∈ Finset.range p.1, (1 - ‖Q‖^(k+1))) *
         (∏ k ∈ Finset.range p.2.1, (1 - ‖Q‖^(k+1))) *
         (∏ k ∈ Finset.range p.2.2, (1 - ‖Q‖^(k+1))))) :=
    summable_majorant3 a b lam ‖Q‖ (norm_nonneg _) hQ
  refine hF.of_norm_bounded (fun p => ?_)
  · obtain ⟨s,t,u⟩ := p
    unfold PinfTerm
    have hnorm : ‖a^s * b^t * lam^u * Q^(E s t u) /
        (RNotesQseries.qPochhammer Q s * RNotesQseries.qPochhammer Q t *
         RNotesQseries.qPochhammer Q u)‖
        = ‖a‖^s * ‖b‖^t * ‖lam‖^u * ‖Q‖^(E s t u) /
          (‖RNotesQseries.qPochhammer Q s‖ * ‖RNotesQseries.qPochhammer Q t‖ *
           ‖RNotesQseries.qPochhammer Q u‖) := by
      simp only [norm_div, norm_mul, norm_pow]
    rw [hnorm]
    have hs := norm_qPochhammer_ge Q hQ s
    have ht := norm_qPochhammer_ge Q hQ t
    have hu := norm_qPochhammer_ge Q hQ u
    have hps : 0 < ∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1)) := by
      apply Finset.prod_pos
      intro k hk
      have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
      linarith
    have hpt : 0 < ∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1)) := by
      apply Finset.prod_pos
      intro k hk
      have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
      linarith
    have hpu : 0 < ∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1)) := by
      apply Finset.prod_pos
      intro k hk
      have hk1 : ‖Q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
      linarith
    have hnum : 0 ≤ ‖a‖^s * ‖b‖^t * ‖lam‖^u * ‖Q‖^(E s t u) := by positivity
    have hst : (∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) *
        (∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1)))
        ≤ ‖RNotesQseries.qPochhammer Q s‖ * ‖RNotesQseries.qPochhammer Q t‖ :=
      mul_le_mul hs ht hpt.le (norm_nonneg _)
    have hstu : (∏ k ∈ Finset.range s, (1 - ‖Q‖^(k+1))) *
        (∏ k ∈ Finset.range t, (1 - ‖Q‖^(k+1))) *
        (∏ k ∈ Finset.range u, (1 - ‖Q‖^(k+1)))
        ≤ ‖RNotesQseries.qPochhammer Q s‖ * ‖RNotesQseries.qPochhammer Q t‖ *
          ‖RNotesQseries.qPochhammer Q u‖ :=
      mul_le_mul hst hu hpu.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    apply div_le_div_of_nonneg_left hnum
    · exact mul_pos (mul_pos hps hpt) hpu
    · exact hstu

/-- The finite `s`-sum of `PinfCst` at `s + u = n`. -/
lemma finite_PinfCst_sum (Q a lam : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    (∑ s ∈ Finset.range (n+1), PinfCst Q a lam s (n-s)) =
      Q^(n*(n+1)/2) * (∏ j ∈ Finset.range n, (a + lam * Q^j)) /
        RNotesQseries.qPochhammer Q n := by
  rw [← Finset.sum_range_reflect (fun s => PinfCst Q a lam s (n-s)) (n+1)]
  rw [finite_q_binomial_linear_product Q a lam n]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2]
  have hq := qGauss_mul_qPoch Q n i hi'
  have hE : (n-i)*((n-i)+1)/2 + (n-i)*i + i*i = n*(n+1)/2 + i*(i-1)/2 := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + i := ⟨n - i, (Nat.sub_add_cancel hi').symm⟩
    have hmi : n - i = m := by omega
    rw [hmi, hm]
    cases i with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel, Nat.mul_comm (j + 1) j]
      have h1 := two_Delta m
      have h2 := two_Delta (m + (j + 1))
      have h3 := two_Delta j
      simp only [Delta] at h1 h2 h3
      nlinarith [h1, h2, h3]
  unfold PinfCst qBinTerm
  rw [hE, pow_add]
  have hq' : qGauss Q n i *
      (RNotesQseries.qPochhammer Q (n-i) * RNotesQseries.qPochhammer Q i)
      = RNotesQseries.qPochhammer Q n := by
    rw [← hq]
    ring
  rw [div_eq_div_iff]
  · rw [show Q ^ (n * (n + 1) / 2) *
        (a ^ (n - i) * lam ^ i * Q ^ (i * (i - 1) / 2) * qGauss Q n i) *
        (RNotesQseries.qPochhammer Q (n - i) * RNotesQseries.qPochhammer Q i)
        = Q ^ (n * (n + 1) / 2) * (a ^ (n - i) * lam ^ i * Q ^ (i * (i - 1) / 2)) *
          (qGauss Q n i *
            (RNotesQseries.qPochhammer Q (n - i) * RNotesQseries.qPochhammer Q i)) by ring]
    rw [hq']
    ring
  · exact mul_ne_zero (qPochhammer_ne_zero_of_norm_lt_one Q hQ (n-i))
      (qPochhammer_ne_zero_of_norm_lt_one Q hQ i)
  · exact qPochhammer_ne_zero_of_norm_lt_one Q hQ n

/-- Lemma 40: the `P_∞` factorization. -/
theorem P_infinity_factorization (Q a b lam : ℂ) (hQ : ‖Q‖ < 1)
    (hden : ∀ n : ℕ, 1 + b * Q^(n+1) ≠ 0) :
    Pinf Q a b lam = RNotes.qPochhammerInfinity (-b*Q) Q * G Q a b lam := by
  -- `((s,u),t) ↦ (s,t,u)`: puts the `t` index (summed by `PinfTerm_tsum`) last.
  let e : ((ℕ × ℕ) × ℕ) ≃ (ℕ × ℕ × ℕ) :=
    { toFun := fun q => (q.1.1, q.2, q.1.2)
      invFun := fun p => ((p.1, p.2.2), p.2.1)
      left_inv := by intro q; rcases q with ⟨⟨s,u⟩,t⟩; rfl
      right_inv := by intro p; rcases p with ⟨s,t,u⟩; rfl }
  have hsum : Summable (fun p : ℕ × ℕ × ℕ => PinfTerm Q a b lam p) :=
    PinfTerm_summable Q a b lam hQ
  have hsum' : Summable
      (fun q : (ℕ × ℕ) × ℕ => PinfTerm Q a b lam (q.1.1, q.2, q.1.2)) :=
    (e.summable_iff (f := fun p => PinfTerm Q a b lam p)).mpr hsum
  have hstep12 : Pinf Q a b lam =
      ∑' su : ℕ × ℕ, ∑' t : ℕ, PinfTerm Q a b lam (su.1, t, su.2) := by
    rw [Pinf]
    calc (∑' p : ℕ × ℕ × ℕ, PinfTerm Q a b lam p)
        = ∑' q : (ℕ × ℕ) × ℕ, PinfTerm Q a b lam (q.1.1, q.2, q.1.2) :=
          (e.tsum_eq (fun p => PinfTerm Q a b lam p)).symm
      _ = ∑' su : ℕ × ℕ, ∑' t : ℕ, PinfTerm Q a b lam (su.1, t, su.2) :=
          hsum'.tsum_prod
  have hstep3 : (∑' su : ℕ × ℕ, ∑' t : ℕ, PinfTerm Q a b lam (su.1, t, su.2)) =
      ∑' su : ℕ × ℕ, PinfCst Q a lam su.1 su.2 *
        RNotes.qPochhammerInfinity (-b * Q^(su.1+su.2+1)) Q := by
    apply tsum_congr
    intro su
    exact PinfTerm_tsum Q a b lam hQ su.1 su.2
  have hstep4 : (∑' su : ℕ × ℕ, PinfCst Q a lam su.1 su.2 *
        RNotes.qPochhammerInfinity (-b * Q^(su.1+su.2+1)) Q) =
      ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PinfCst Q a lam p.1 p.2 * RNotes.qPochhammerInfinity (-b * Q^(p.1+p.2+1)) Q := by
    have key : ∀ g : ℕ × ℕ → ℂ, Summable g →
        ∑' su, g su = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p := by
      intro g hg
      have hsig : Summable
          (fun x : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) => g x.2) :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff (f := g)).mpr hg
      calc ∑' su, g su
          = ∑' x : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n), g x.2 :=
            (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq g).symm
        _ = ∑' n : ℕ, ∑' c : Finset.HasAntidiagonal.antidiagonal n, g c :=
            hsig.tsum_sigma' (fun n => (hasSum_fintype _).summable)
        _ = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p := by
            refine tsum_congr (fun n => ?_)
            rw [tsum_fintype, Finset.sum_coe_sort]
    have hg : Summable (fun su : ℕ × ℕ => PinfCst Q a lam su.1 su.2 *
        RNotes.qPochhammerInfinity (-b * Q^(su.1+su.2+1)) Q) :=
      hsum'.prod.congr (fun su => PinfTerm_tsum Q a b lam hQ su.1 su.2)
    exact key _ hg
  have hrow : ∀ n : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PinfCst Q a lam p.1 p.2 * RNotes.qPochhammerInfinity (-b * Q^(p.1+p.2+1)) Q) =
      RNotes.qPochhammerInfinity (-b*Q) Q * Gterm Q a b lam n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcongr : (∑ k ∈ Finset.range (n+1), PinfCst Q a lam k (n-k) *
        RNotes.qPochhammerInfinity (-b * Q^(k+(n-k)+1)) Q) =
        ∑ k ∈ Finset.range (n+1), PinfCst Q a lam k (n-k) *
          RNotes.qPochhammerInfinity (-b * Q^(n+1)) Q := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by
        have := Finset.mem_range.mp hk
        omega
      have hkn : k + (n-k) + 1 = n+1 := by omega
      rw [hkn]
    rw [hcongr]
    rw [← Finset.sum_mul]
    rw [finite_PinfCst_sum Q a lam hQ n]
    have hshift := RNotes.qPochhammerInfinity_eq_finite_mul_shift (-b*Q) Q hQ n
    have harg : -b*Q * Q^n = -b * Q^(n+1) := by ring
    rw [harg] at hshift
    have hne : RNotes.Upstream.finiteQPoch (-b*Q) Q n ≠ 0 := by
      rw [RNotes.finiteQPoch_eq_qPochhammerFactor_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      have harg2 : RNotes.qPochhammerFactor (-b*Q) Q k = 1 + b * Q^(k+1) := by
        unfold RNotes.qPochhammerFactor
        ring
      rw [harg2]
      exact hden k
    have hshift' : RNotes.qPochhammerInfinity (-b*Q^(n+1)) Q =
        RNotes.qPochhammerInfinity (-b*Q) Q / RNotes.Upstream.finiteQPoch (-b*Q) Q n := by
      rw [eq_div_iff hne]
      rw [mul_comm]
      exact hshift.symm
    rw [hshift']
    unfold Gterm
    field_simp
  rw [hstep12, hstep3, hstep4]
  simp only [hrow]
  rw [G]
  rw [tsum_mul_left]

/-- The finite q-Pochhammer symbol as a range product. -/
lemma qPoch_eq_prod (a q : ℂ) (n : ℕ) :
    RNotesQseries.qPoch a q n = ∏ j ∈ Finset.range n, (1 - a * q^j) := by
  change RNotes.Upstream.finiteQPoch a q n = _
  rw [RNotes.finiteQPoch_eq_qPochhammerFactor_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rfl

/-- Hirschhorn's `S_0` series. -/
noncomputable def S0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
    RNotesQseries.qPoch (q^4) (q^4) n

/-- Hirschhorn's `S_1` series. -/
noncomputable def S1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
    RNotesQseries.qPoch (q^4) (q^4) n

/-- The `n`-th summand of `G(q^2, q^{-1}, 1, 1)` is the `n`-th summand of `S_0`. -/
lemma Gterm_denom (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    Gterm (q^2) (q⁻¹) 1 1 n = RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
      RNotesQseries.qPoch (q^4) (q^4) n := by
  unfold Gterm
  have hprod : (∏ j ∈ Finset.range n, (q⁻¹ + 1 * (q^2)^j)) =
      (q⁻¹)^n * RNotesQseries.qPoch (-q) (q^2) n := by
    rw [qPoch_eq_prod]
    rw [show (q⁻¹)^n = ∏ j ∈ Finset.range n, q⁻¹ by simp]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    field_simp
    ring
  have hpow : (q^2)^(n*(n+1)/2) * (q⁻¹)^n = q^(n*n) := by
    rw [← pow_mul]
    have h2 : 2 * (n*(n+1)/2) = n*(n+1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
    rw [h2, inv_pow, show n*(n+1) = n*n + n by ring, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hq), mul_one]
  have hden : RNotesQseries.qPochhammer (q^2) n *
      RNotesQseries.qPoch (-1*(q^2)) (q^2) n =
      RNotesQseries.qPoch (q^4) (q^4) n := by
    rw [qPochhammer_eq_prod_range, qPoch_eq_prod, qPoch_eq_prod]
    rw [show -1*(q^2) = -(q^2) by ring]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [hprod, hden, ← hpow]
  ring

/-- The `n`-th summand of `G(q^2, q, 1, q^2)` is the `n`-th summand of `S_1`. -/
lemma Gterm_num (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    Gterm (q^2) q 1 (q^2) n = RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
      RNotesQseries.qPoch (q^4) (q^4) n := by
  unfold Gterm
  have hprod : (∏ j ∈ Finset.range n, (q + q^2 * (q^2)^j)) =
      q^n * RNotesQseries.qPoch (-q) (q^2) n := by
    rw [qPoch_eq_prod]
    rw [show q^n = ∏ j ∈ Finset.range n, q by simp]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    ring
  have hpow : (q^2)^(n*(n+1)/2) * q^n = q^(n*n+2*n) := by
    rw [← pow_mul]
    have h2 : 2 * (n*(n+1)/2) = n*(n+1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
    rw [h2, ← pow_add]
    congr 1
    ring
  have hden : RNotesQseries.qPochhammer (q^2) n *
      RNotesQseries.qPoch (-1*(q^2)) (q^2) n =
      RNotesQseries.qPoch (q^4) (q^4) n := by
    rw [qPochhammer_eq_prod_range, qPoch_eq_prod, qPoch_eq_prod]
    rw [show -1*(q^2) = -(q^2) by ring]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [hprod, hden, ← hpow]
  ring

/-- Lemma 41: the denominator continuants tend to `(-Q;Q)_∞ S_0(q)`. -/
theorem denominator_limit_series (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => ch03D (fun k : ℕ => q^k + q^(2*k)) n) atTop
      (𝓝 (RNotes.qPochhammerInfinity (-(q^2)) (q^2) * S0 q)) := by
  have hQ : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hcongr : (fun n : ℕ => ch03D (fun k : ℕ => q^k + q^(2*k)) n)
      = (fun n : ℕ => Pfin (q^2) (q⁻¹) 1 1 n) := by
    funext n
    exact ch03D_eq_Pfin q hq n
  rw [hcongr]
  have hden : ∀ n : ℕ, 1 + 1*(q^2)^(n+1) ≠ 0 := by
    intro n h
    have h1 : ‖(q^2)^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (q^2)) hQ (by norm_num)
    have h2 : (q^2)^(n+1) = -1 := by
      have := eq_neg_of_add_eq_zero_right h
      simpa using this
    rw [h2, norm_neg, norm_one] at h1
    exact lt_irrefl 1 h1
  have hfac := P_infinity_factorization (q^2) (q⁻¹) 1 1 hQ hden
  have hG : G (q^2) (q⁻¹) 1 1 = S0 q := by
    unfold G S0
    apply tsum_congr
    intro n
    exact Gterm_denom q hq n
  have hlim := Pfin_tendsto_Pinf (q^2) (q⁻¹) 1 1 hQ
  rw [hfac, hG, show -1*(q^2) = -(q^2) by ring] at hlim
  exact hlim

/-- Lemma 42: the numerator continuants tend to `(-Q;Q)_∞ S_1(q)`. -/
theorem numerator_limit_series (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => ch03N (fun k : ℕ => q^k + q^(2*k)) n) atTop
      (𝓝 (RNotes.qPochhammerInfinity (-(q^2)) (q^2) * S1 q)) := by
  have hQ : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hden : ∀ n : ℕ, 1 + 1*(q^2)^(n+1) ≠ 0 := by
    intro n h
    have h1 : ‖(q^2)^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (q^2)) hQ (by norm_num)
    have h2 : (q^2)^(n+1) = -1 := by
      have := eq_neg_of_add_eq_zero_right h
      simpa using this
    rw [h2, norm_neg, norm_one] at h1
    exact lt_irrefl 1 h1
  have hshift : Tendsto (fun n : ℕ => ch03N (fun k : ℕ => q^k + q^(2*k)) (n+1)) atTop
      (𝓝 (Pinf (q^2) 1 q (q^2))) := by
    have hcongr : (fun n : ℕ => ch03N (fun k : ℕ => q^k + q^(2*k)) (n+1))
        = (fun n : ℕ => Pfin (q^2) 1 q (q^2) n) := by
      funext n
      exact ch03N_eq_Pfin q hq n
    rw [hcongr]
    exact Pfin_tendsto_Pinf (q^2) 1 q (q^2) hQ
  have hmain : Tendsto (fun n : ℕ => ch03N (fun k : ℕ => q^k + q^(2*k)) n) atTop
      (𝓝 (Pinf (q^2) 1 q (q^2))) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  have hswap : Pinf (q^2) 1 q (q^2) = Pinf (q^2) q 1 (q^2) := Pinf_swap _ _ _ _
  have hfac := P_infinity_factorization (q^2) q 1 (q^2) hQ hden
  have hG : G (q^2) q 1 (q^2) = S1 q := by
    unfold G S1
    apply tsum_congr
    intro n
    exact Gterm_num q hq n
  rw [hswap, hfac, hG, show -1*(q^2) = -(q^2) by ring] at hmain
  exact hmain

end
end RamanujanLostNotebook.PartI


