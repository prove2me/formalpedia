-- Prove2me | solution 1 for PRUMicrocrypt.lemma_H_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:49:03.710287+00:00
-- url     : https://prove2.me/submissions/4ec3c6c9-ca49-4ee4-8d95-a6b3c9cbc204

import Mathlib
import Definitions.hex_3a.hex_1d.Def_PRUMicrocrypt_QueryAlg

set_option autoImplicit false

namespace PRUMicrocrypt
namespace LH1

variable {𝒦 ℋ : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- one step: `‖U T k − T M k‖² ≤ ‖k‖² − ‖M k‖² + 2η` -/
lemma step (T : 𝒦 →L[ℂ] ℋ) (hT : ‖T‖ ≤ 1) (M : 𝒦 →L[ℂ] 𝒦) (hM : ‖M‖ ≤ 1)
    (U : ℋ →L[ℂ] ℋ) (hU : U ∈ unitary (ℋ →L[ℂ] ℋ)) (η : ℝ)
    (hη : ‖ContinuousLinearMap.adjoint T ∘L U ∘L T - M‖ ≤ η) (k : 𝒦) (hk : ‖k‖ ≤ 1) :
    ‖U (T k) - T (M k)‖ ^ 2 ≤ ‖k‖ ^ 2 - ‖M k‖ ^ 2 + 2 * η := by
  set D := ContinuousLinearMap.adjoint T ∘L U ∘L T - M with hD
  have hmk : ‖M k‖ ≤ ‖k‖ := by
    calc ‖M k‖ ≤ ‖M‖ * ‖k‖ := M.le_opNorm k
      _ ≤ 1 * ‖k‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
      _ = ‖k‖ := one_mul _
  have hmk1 : ‖M k‖ ≤ 1 := le_trans hmk hk
  have hTx : ∀ x : 𝒦, ‖T x‖ ≤ ‖x‖ := by
    intro x
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have h1 : ‖U (T k)‖ ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hU]
    exact pow_le_pow_left₀ (norm_nonneg _) (hTx k) 2
  have h2 : ‖T (M k)‖ ^ 2 ≤ ‖M k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hTx _) 2
  -- the cross term
  have hcross : RCLike.re (inner ℂ (U (T k)) (T (M k))) =
      ‖M k‖ ^ 2 + RCLike.re (inner ℂ (D k) (M k)) := by
    have e1 : inner ℂ (U (T k)) (T (M k)) =
        inner ℂ (ContinuousLinearMap.adjoint T (U (T k))) (M k) := by
      rw [ContinuousLinearMap.adjoint_inner_left]
    have e2 : ContinuousLinearMap.adjoint T (U (T k)) = M k + D k := by
      rw [hD]; simp
    rw [e1, e2, inner_add_left, map_add]
    congr 1
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hDk : |RCLike.re (inner ℂ (D k) (M k))| ≤ η := by
    calc |RCLike.re (inner ℂ (D k) (M k))| ≤ ‖inner ℂ (D k) (M k)‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖D k‖ * ‖M k‖ := norm_inner_le_norm _ _
      _ ≤ (‖D‖ * ‖k‖) * ‖M k‖ := mul_le_mul_of_nonneg_right (D.le_opNorm k) (norm_nonneg _)
      _ ≤ (‖D‖ * 1) * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hk (norm_nonneg _)) hmk1 (norm_nonneg _)
          positivity
      _ ≤ η := by simpa using hη
  rw [@norm_sub_sq ℂ ℋ _ _ _, hcross]
  have := abs_le.1 hDk
  nlinarith

lemma traj_succ {X : Type*} (F : ℕ → X → X) (x₀ : X) (i : ℕ) :
    trajectory F x₀ (i + 1) = F i (trajectory F x₀ i) := rfl

lemma traj_zero {X : Type*} (F : ℕ → X → X) (x₀ : X) : trajectory F x₀ 0 = x₀ := rfl

theorem main (t : ℕ) (T : 𝒦 →L[ℂ] ℋ) (hT : ‖T‖ ≤ 1)
    (M : ℕ → 𝒦 →L[ℂ] 𝒦) (hM : ∀ i < t, ‖M i‖ ≤ 1)
    (U : ℕ → ℋ →L[ℂ] ℋ) (hU : ∀ i < t, U i ∈ unitary (ℋ →L[ℂ] ℋ))
    (η : ℝ) (hη : ∀ i < t, ‖ContinuousLinearMap.adjoint T ∘L U i ∘L T - M i‖ ≤ η)
    (K₀ : 𝒦) (hK₀ : ‖K₀‖ = 1) (Φ₀ : ℋ) (d₀ : ℝ) (hd₀ : ‖Φ₀ - T K₀‖ ≤ d₀) :
    ‖trajectory (fun i Φ => U i Φ) Φ₀ t - T (trajectory (fun i K => M i K) K₀ t)‖ ≤
      d₀ + Real.sqrt ((t : ℝ) * (1 - ‖trajectory (fun i K => M i K) K₀ t‖ ^ 2) +
        2 * (t : ℝ) ^ 2 * η) := by
  set Kt := fun i => trajectory (fun i K => M i K) K₀ i with hKt
  set Ph := fun i => trajectory (fun i Φ => U i Φ) Φ₀ i with hPh
  set w := fun i => U i (T (Kt i)) - T (M i (Kt i)) with hw
  have hKs : ∀ i, Kt (i + 1) = M i (Kt i) := fun i => rfl
  have hPs : ∀ i, Ph (i + 1) = U i (Ph i) := fun i => rfl
  -- norms of K
  have hK1 : ∀ i, i ≤ t → ‖Kt i‖ ≤ 1 := by
    intro i
    induction i with
    | zero => intro _; show ‖K₀‖ ≤ 1; rw [hK₀]
    | succ i ih =>
      intro hi
      rw [hKs]
      calc ‖M i (Kt i)‖ ≤ ‖M i‖ * ‖Kt i‖ := (M i).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul (hM i (by omega)) (ih (by omega)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  -- error recursion
  have hE : ∀ n, n ≤ t → ‖Ph n - T (Kt n)‖ ≤ d₀ + ∑ i ∈ Finset.range n, ‖w i‖ := by
    intro n
    induction n with
    | zero =>
      intro _
      show ‖Φ₀ - T K₀‖ ≤ d₀ + ∑ i ∈ Finset.range 0, ‖w i‖
      simpa using hd₀
    | succ n ih =>
      intro hn
      have e : Ph (n + 1) - T (Kt (n + 1)) = U n (Ph n - T (Kt n)) + w n := by
        rw [hPs, hKs, hw]; simp only [map_sub]; abel
      rw [e, Finset.sum_range_succ]
      calc ‖U n (Ph n - T (Kt n)) + w n‖ ≤ ‖U n (Ph n - T (Kt n))‖ + ‖w n‖ := norm_add_le _ _
        _ = ‖Ph n - T (Kt n)‖ + ‖w n‖ := by
            rw [ContinuousLinearMap.norm_map_of_mem_unitary (hU n (by omega))]
        _ ≤ _ := by linarith [ih (by omega)]
  -- squared step bound and telescoping
  have hw2 : ∀ i < t, ‖w i‖ ^ 2 ≤ ‖Kt i‖ ^ 2 - ‖Kt (i + 1)‖ ^ 2 + 2 * η := by
    intro i hi
    rw [hKs]
    exact step T hT (M i) (hM i hi) (U i) (hU i hi) η (hη i hi) (Kt i) (hK1 i hi.le)
  have hsum2 : ∑ i ∈ Finset.range t, ‖w i‖ ^ 2 ≤ 1 - ‖Kt t‖ ^ 2 + 2 * t * η := by
    calc ∑ i ∈ Finset.range t, ‖w i‖ ^ 2
        ≤ ∑ i ∈ Finset.range t, (‖Kt i‖ ^ 2 - ‖Kt (i + 1)‖ ^ 2 + 2 * η) :=
          Finset.sum_le_sum (fun i hi => hw2 i (Finset.mem_range.1 hi))
      _ = ‖Kt 0‖ ^ 2 - ‖Kt t‖ ^ 2 + 2 * t * η := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i => ‖Kt i‖ ^ 2)]
          simp; ring
      _ = 1 - ‖Kt t‖ ^ 2 + 2 * t * η := by
          show ‖K₀‖ ^ 2 - _ + _ = _
          rw [hK₀]; ring
  have hcs : (∑ i ∈ Finset.range t, ‖w i‖) ^ 2 ≤ t * ∑ i ∈ Finset.range t, ‖w i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun i => ‖w i‖)
    simpa using this
  have hsq : ∑ i ∈ Finset.range t, ‖w i‖ ≤
      Real.sqrt ((t : ℝ) * (1 - ‖Kt t‖ ^ 2) + 2 * (t : ℝ) ^ 2 * η) := by
    apply Real.le_sqrt_of_sq_le
    calc (∑ i ∈ Finset.range t, ‖w i‖) ^ 2 ≤ t * ∑ i ∈ Finset.range t, ‖w i‖ ^ 2 := hcs
      _ ≤ t * (1 - ‖Kt t‖ ^ 2 + 2 * t * η) :=
          mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg t)
      _ = _ := by ring
  have := hE t le_rfl
  exact le_trans this (by linarith)

end LH1
end PRUMicrocrypt

open PRUMicrocrypt in
theorem solution {𝒦 ℋ : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (t : ℕ) (T : 𝒦 →L[ℂ] ℋ) (hT : ‖T‖ ≤ 1)
    (M : ℕ → 𝒦 →L[ℂ] 𝒦) (hM : ∀ i < t, ‖M i‖ ≤ 1)
    (U : ℕ → ℋ →L[ℂ] ℋ) (hU : ∀ i < t, U i ∈ unitary (ℋ →L[ℂ] ℋ))
    (η : ℝ) (hη : ∀ i < t, ‖ContinuousLinearMap.adjoint T ∘L U i ∘L T - M i‖ ≤ η)
    (K₀ : 𝒦) (hK₀ : ‖K₀‖ = 1) (Φ₀ : ℋ) (d₀ : ℝ) (hd₀ : ‖Φ₀ - T K₀‖ ≤ d₀) :
    ‖trajectory (fun i Φ => U i Φ) Φ₀ t - T (trajectory (fun i K => M i K) K₀ t)‖ ≤
      d₀ + Real.sqrt ((t : ℝ) * (1 - ‖trajectory (fun i K => M i K) K₀ t‖ ^ 2) +
        2 * (t : ℝ) ^ 2 * η) :=
  LH1.main t T hT M hM U hU η hη K₀ hK₀ Φ₀ d₀ hd₀
