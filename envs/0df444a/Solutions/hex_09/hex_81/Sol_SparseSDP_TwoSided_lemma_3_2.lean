-- Prove2me | solution 1 for SparseSDP.TwoSided.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:30:32.810592+00:00
-- url     : https://prove2.me/submissions/d295c0a8-e71b-4132-9d25-a49123d4f5ea

import Theorems.hex_b7.hex_6d.Thm_SparseSDP_TwoSided_lemma_3_1

open Matrix
open scoped Matrix.Norms.L2Operator
namespace SparseSDP.TwoSided

lemma clip_bounds (B z : ℝ) (hB : 0 < B) :
    |clip B z| ≤ B ∧ (clip B z) ^ 2 ≤ z ^ 2 ∧ |clip B z - z| ≤ z ^ 2 / B := by
  unfold clip
  rcases le_total z (-B) with hz | hz
  · rw [min_eq_left (by linarith), max_eq_left hz]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    constructor
    · linarith
    constructor
    · nlinarith
    · apply (le_div_iff₀ hB).2
      nlinarith [sq_nonneg (z + B)]
  · rcases le_total z B with hz' | hz'
    · rw [min_eq_left hz', max_eq_right hz]
      simp only [sub_self, abs_zero]
      exact ⟨abs_le.mpr ⟨hz, hz'⟩, le_rfl, div_nonneg (sq_nonneg _) hB.le⟩
    · rw [min_eq_right hz', max_eq_right (by linarith)]
      rw [abs_of_nonneg hB.le, abs_of_nonpos (by linarith)]
      constructor
      · rfl
      constructor
      · nlinarith
      · apply (le_div_iff₀ hB).2
        nlinarith [sq_nonneg (z - B)]

lemma hs_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (ψ : Fin n → 𝕜) (R : ℝ) (hA : A.IsHermitian) :
    hs A ((R : 𝕜) • vecMulVec ψ (star ψ)) =
      R * RCLike.re (star ψ ⬝ᵥ (A *ᵥ ψ)) := by
  unfold hs
  rw [hA.eq, Matrix.mul_smul, Matrix.trace_smul]
  change RCLike.re ((R : 𝕜) * _) = _
  rw [RCLike.re_ofReal_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

end SparseSDP.TwoSided

open SparseSDP.TwoSided in
theorem solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (ψ : Fin n → 𝕜)
    (ω R B : ℝ) (hA : A.IsHermitian) (hω : ‖A‖ ≤ ω) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hR : 0 < R) (hB : 0 < B) :
    (∀ i, |zHat A ψ R B i| ≤ B) ∧
    ∑ i, ‖ψ i‖ ^ 2 * zHat A ψ R B i ^ 2 ≤ R ^ 2 * ω ^ 2 ∧
    |∑ i, ‖ψ i‖ ^ 2 * zHat A ψ R B i - hs A ((R : 𝕜) • vecMulVec ψ (star ψ))| ≤
      R ^ 2 * ω ^ 2 / B := by
  classical
  obtain ⟨hmean, hsecond, hnorm⟩ := lemma_3_1 A ψ ω hA hω hψ
  have hm : ∑ i, ‖ψ i‖ ^ 2 * (R * zEst A ψ i) ^ 2 ≤ R ^ 2 * ω ^ 2 := by
    calc
      _ = R ^ 2 * ∑ i, ‖ψ i‖ ^ 2 * zEst A ψ i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsecond.trans hnorm) (sq_nonneg R)
  have he : ∑ i, ‖ψ i‖ ^ 2 * (R * zEst A ψ i) =
      hs A ((R : 𝕜) • vecMulVec ψ (star ψ)) := by
    rw [hs_rankOne A ψ R hA, ← hmean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨fun i => (clip_bounds B (R * zEst A ψ i) hB).1, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hm
    exact mul_le_mul_of_nonneg_left
      (clip_bounds B (R * zEst A ψ i) hB).2.1 (sq_nonneg _)
  · rw [← he, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |‖ψ i‖ ^ 2 * zHat A ψ R B i -
          ‖ψ i‖ ^ 2 * (R * zEst A ψ i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ‖ψ i‖ ^ 2 * |zHat A ψ R B i - R * zEst A ψ i| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ i, ‖ψ i‖ ^ 2 * ((R * zEst A ψ i) ^ 2 / B) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (clip_bounds B (R * zEst A ψ i) hB).2.2 (sq_nonneg _)
      _ = (∑ i, ‖ψ i‖ ^ 2 * (R * zEst A ψ i) ^ 2) / B := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hm hB.le

