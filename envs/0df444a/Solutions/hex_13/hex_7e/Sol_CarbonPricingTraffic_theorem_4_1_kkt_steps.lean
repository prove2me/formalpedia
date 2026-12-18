-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_1_kkt_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:53:04.642483+00:00
-- url     : https://prove2.me/submissions/a88e4e1d-2eb4-4ac9-8c69-479e7d7f2697

import Mathlib

theorem solution {P J m : Type} [Fintype P] [Fintype J] [Fintype m]
    [DecidableEq J] :
    (∀ (τx : P → ℝ) (gx : J → P → ℝ) (x xs : P → ℝ) (lam α : J → ℝ) (Js : Finset J),
      (∀ j, 0 ≤ lam j) → (∀ j, 0 < α j) → (∀ j, j ∉ Js → lam j = 0) →
      (∀ j ∈ Js, ∑ p, gx j p * (x p - xs p) ≤ 0) →
      ∑ p, τx p * (x p - xs p) ≥ -∑ j, lam j * ∑ p, α j * gx j p * (x p - xs p) →
      (∑ j, lam j * ∑ p, α j * gx j p * (x p - xs p) =
          ∑ j ∈ Js, lam j * ∑ p, α j * gx j p * (x p - xs p)) ∧
        0 ≤ ∑ p, τx p * (x p - xs p)) ∧
    (∀ (A : Matrix m P ℝ) (b : m → ℝ) (μ : m → ℝ) (x xs : P → ℝ),
      (∀ i, 0 ≤ μ i) → (∀ i, (A.mulVec x) i ≤ b i) → μ ⬝ᵥ (b - A.mulVec xs) = 0 →
      0 ≤ (-(Matrix.vecMul μ A)) ⬝ᵥ (x - xs)) := by
  refine ⟨fun τx gx x xs lam α Js hlam hα hz hact hst => ?_, fun A b μ x xs hμ hAx hcs => ?_⟩
  · have hres : ∑ j, lam j * ∑ p, α j * gx j p * (x p - xs p) =
        ∑ j ∈ Js, lam j * ∑ p, α j * gx j p * (x p - xs p) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [hz j hj, zero_mul]
    refine ⟨hres, ?_⟩
    have hnp : ∑ j ∈ Js, lam j * ∑ p, α j * gx j p * (x p - xs p) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      have e : ∑ p, α j * gx j p * (x p - xs p) = α j * ∑ p, gx j p * (x p - xs p) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam j)
        (mul_nonpos_of_nonneg_of_nonpos (hα j).le (hact j hj))
    linarith
  · rw [neg_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub]
    have h1 : μ ⬝ᵥ (A.mulVec x - A.mulVec xs) =
        μ ⬝ᵥ (A.mulVec x - b) + μ ⬝ᵥ (b - A.mulVec xs) := by
      rw [← dotProduct_add]; congr 1; abel
    have h2 : μ ⬝ᵥ (A.mulVec x - b) ≤ 0 := by
      unfold dotProduct
      exact Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hμ i) (by simp only [Pi.sub_apply]; linarith [hAx i])
    rw [h1, hcs]
    linarith
