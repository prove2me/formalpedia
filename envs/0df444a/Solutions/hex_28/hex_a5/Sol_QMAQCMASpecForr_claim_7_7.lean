-- Prove2me | solution 1 for QMAQCMASpecForr.claim_7_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:27:36.723658+00:00
-- url     : https://prove2.me/submissions/d449ffe2-a224-4bb3-9fa3-e985d9958407

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong
import Theorems.hex_64.hex_89.Thm_QMAQCMASpecForr_claim_7_6

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical
open scoped Matrix.Norms.L2Operator

namespace Claim77Proof

variable {m : Type} [Fintype m] [DecidableEq m]

lemma opNorm_eq (A : Matrix m m ℂ) : QMAQCMASpecForr.opNorm A = ‖A‖ := rfl

/-- A matrix whose entries are bounded by `ε` has operator norm at most `(#index) · ε`. -/
lemma norm_le_card_mul (A : Matrix m m ℂ) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ (Fintype.card m : ℝ) * ε := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hx : ∀ j, 0 ≤ ‖x j‖ := fun j => norm_nonneg _
  set y := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := m)).trans
    LinearMap.toContinuousLinearMap A) x with hy
  have hyi : ∀ i, y i = ∑ j, A i j * x j := by
    intro i
    rfl
  have hbound : ∀ i, ‖y i‖ ≤ ε * ∑ j, ‖x j‖ := by
    intro i
    rw [hyi, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i j) (hx j)
  have hcs : (∑ j, ‖x j‖) ^ 2 ≤ (Fintype.card m : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset m)) (f := fun j => ‖x j‖)
    simpa using this
  have hsq : ‖y‖ ^ 2 ≤ ((Fintype.card m : ℝ) * ε * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : m, (ε * ∑ j, ‖x j‖) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have := hbound i
          have h0 := norm_nonneg (y i)
          nlinarith
      _ = (Fintype.card m : ℝ) * (ε ^ 2 * (∑ j, ‖x j‖) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (Fintype.card m : ℝ) * (ε ^ 2 * ((Fintype.card m : ℝ) * ∑ j, ‖x j‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((Fintype.card m : ℝ) * ε) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by ring
  have h1 : 0 ≤ (Fintype.card m : ℝ) * ε * ‖x‖ := by positivity
  nlinarith [norm_nonneg y, sq_nonneg (‖y‖ - (Fintype.card m : ℝ) * ε * ‖x‖)]

end Claim77Proof

open Claim77Proof

/-- **Claim 7.7** (proof of Lemma 7.3; arXiv:2511.09551v2, p. 34). -/
theorem solution (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (s : Fin ℓ → Cube n) :
    uProb κ s (fun U => ¬ (opNorm (MS κ s) - ρ ≤ opNorm (MSU s U) ∧
        ∀ Δ : Finset (Cube n), Δ ⊆ elems s →
          opNorm (principal (HUH U) Δ) ≤ opNorm (principal (MSfull κ s) Δ) + ρ)) ≤
      2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2))) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set ρ' : ℝ := ρ / ℓ with hρ'
  have hρ'0 : 0 ≤ ρ' := div_nonneg hρ hℓpos.le
  have h76 := claim_7_6 n ℓ hℓ κ hκ0 hκ1 ρ' hρ'0 s
  -- nonnegative weights
  have hγ : ∀ y, 0 ≤ gammaS s y := by
    intro y
    unfold gammaS
    positivity
  have hw0 : ∀ U, 0 ≤ uWeight κ s U := by
    intro U
    unfold uWeight
    apply Finset.prod_nonneg
    intro y _
    have h1 : Real.exp (-κ * gammaS s y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hγ y]
    have h2 := Real.exp_pos (-κ * gammaS s y)
    unfold pIn
    split_ifs <;> linarith
  have hE : ((elems s).card : ℝ) ≤ ℓ := by
    have : (elems s).card ≤ ℓ := by
      unfold elems
      exact (Finset.card_image_le).trans (by simp)
    exact_mod_cast this
  -- the deterministic implication
  have himp : ∀ U : Finset (Cube n),
      (∀ x ∈ elems s, ∀ x' ∈ elems s, ‖MSfull κ s x x' - HUH U x x'‖ ≤ ρ') →
      (opNorm (MS κ s) - ρ ≤ opNorm (MSU s U) ∧
        ∀ Δ : Finset (Cube n), Δ ⊆ elems s →
          opNorm (principal (HUH U) Δ) ≤ opNorm (principal (MSfull κ s) Δ) + ρ) := by
    intro U hU
    constructor
    · rw [opNorm_eq, opNorm_eq]
      have hd : ‖MS κ s - MSU s U‖ ≤ ρ := by
        have := norm_le_card_mul (MS κ s - MSU s U) ρ' hρ'0 (by
          intro i j
          simp only [Matrix.sub_apply, MS, MSU, principal, Matrix.submatrix_apply]
          exact hU i.1 i.2 j.1 j.2)
        rw [Fintype.card_coe] at this
        calc ‖MS κ s - MSU s U‖ ≤ ((elems s).card : ℝ) * ρ' := this
          _ ≤ ℓ * ρ' := mul_le_mul_of_nonneg_right hE hρ'0
          _ = ρ := by rw [hρ']; field_simp
      have := norm_sub_norm_le (MS κ s) (MSU s U)
      linarith
    · intro Δ hΔ
      rw [opNorm_eq, opNorm_eq]
      have hd : ‖principal (HUH U) Δ - principal (MSfull κ s) Δ‖ ≤ ρ := by
        have := norm_le_card_mul (principal (HUH U) Δ - principal (MSfull κ s) Δ) ρ' hρ'0 (by
          intro i j
          simp only [Matrix.sub_apply, principal, Matrix.submatrix_apply]
          rw [norm_sub_rev]
          exact hU i.1 (hΔ i.2) j.1 (hΔ j.2))
        rw [Fintype.card_coe] at this
        have hΔc : (Δ.card : ℝ) ≤ ℓ := by
          have := Finset.card_le_card hΔ
          have : (Δ.card : ℝ) ≤ (elems s).card := by exact_mod_cast this
          linarith
        calc ‖principal (HUH U) Δ - principal (MSfull κ s) Δ‖ ≤ (Δ.card : ℝ) * ρ' := this
          _ ≤ ℓ * ρ' := mul_le_mul_of_nonneg_right hΔc hρ'0
          _ = ρ := by rw [hρ']; field_simp
      have := norm_sub_norm_le (principal (HUH U) Δ) (principal (MSfull κ s) Δ)
      linarith
  -- compare the two probabilities
  calc _ ≤ uProb κ s (fun U => ∃ x ∈ elems s, ∃ x' ∈ elems s,
          ρ' < ‖MSfull κ s x x' - HUH U x x'‖) := by
        unfold uProb
        apply Finset.sum_le_sum
        intro U _
        split_ifs with h1 h2 h2
        · exact le_refl _
        · exfalso
          apply h1
          apply himp U
          intro x hx x' hx'
          by_contra hc
          exact h2 ⟨x, hx, x', hx', lt_of_not_ge hc⟩
        · exact hw0 U
        · exact le_refl _
    _ ≤ 2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ' ^ 2 * (2 : ℝ) ^ n / 2)) := h76
    _ = 2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2))) := by
        rw [hρ']
        congr 2
        field_simp
