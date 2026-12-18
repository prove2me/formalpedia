-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_3_3_vi_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:40:17.857233+00:00
-- url     : https://prove2.me/submissions/a643d270-2120-4db6-b278-bb5558e5630f

import Mathlib

theorem solution (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (x y xs ys : Fin n → ℝ) :
    (∑ k, (∑ l, A k l * ys l) * (x k - xs k)) + (∑ l, (∑ k, xs k * B k l) * (y l - ys l)) =
      (x - xs) ⬝ᵥ A.mulVec ys + xs ⬝ᵥ B.mulVec (y - ys) := by
  have h1 : (∑ k, (∑ l, A k l * ys l) * (x k - xs k)) = (x - xs) ⬝ᵥ A.mulVec ys := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : (∑ l, (∑ k, xs k * B k l) * (y l - ys l)) = xs ⬝ᵥ B.mulVec (y - ys) := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2]
