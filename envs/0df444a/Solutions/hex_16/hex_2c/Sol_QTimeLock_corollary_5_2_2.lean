-- Prove2me | solution 2 for QTimeLock.corollary_5_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:02:35.65884+00:00
-- url     : https://prove2.me/submissions/4ded006e-4ba6-472d-98c6-91229214c582

import Mathlib

set_option autoImplicit false

namespace QTimeLock.Cor52

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Schur-test style bound on a quadratic form with unit diagonal and `ε`-small off-diagonal. -/
theorem quad_bound (m : ℕ) (a : Fin m → ℝ) (w : Fin m → Fin m → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, w i i ≤ 1) (ho : ∀ i j, i ≠ j → w i j ≤ ε) :
    ∑ i, ∑ j, a i * a j * w i j ≤ (1 + ((m : ℝ) - 1) * ε) * ∑ i, a i ^ 2 := by
  have h1 : ∀ i j, a i * a j * w i j ≤
      (a i ^ 2 + a j ^ 2) / 2 * (ε + if i = j then 1 - ε else 0) := by
    intro i j
    have hw : w i j ≤ ε + if i = j then 1 - ε else 0 := by
      by_cases h : i = j
      · subst h; simpa using hd i
      · simpa [h] using ho i j h
    have hw0 : 0 ≤ ε + if i = j then 1 - ε else 0 := by
      by_cases h : i = j <;> simp [h, hε]
    calc a i * a j * w i j ≤ a i * a j * (ε + if i = j then 1 - ε else 0) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (ha i) (ha j))
      _ ≤ (a i ^ 2 + a j ^ 2) / 2 * (ε + if i = j then 1 - ε else 0) := by
          apply mul_le_mul_of_nonneg_right _ hw0
          nlinarith [sq_nonneg (a i - a j)]
  have hrow : ∀ i : Fin m, ∑ j : Fin m, (ε + if i = j then 1 - ε else 0) = 1 + ((m : ℝ) - 1) * ε := by
    intro i
    simp [Finset.sum_add_distrib]
    ring
  have hcol : ∀ j : Fin m, ∑ i : Fin m, (ε + if i = j then 1 - ε else 0) = 1 + ((m : ℝ) - 1) * ε := by
    intro j
    simp [Finset.sum_add_distrib]
    ring
  calc ∑ i, ∑ j, a i * a j * w i j
      ≤ ∑ i, ∑ j, (a i ^ 2 + a j ^ 2) / 2 * (ε + if i = j then 1 - ε else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (∑ i, a i ^ 2 / 2 * ∑ j, (ε + if i = j then 1 - ε else 0)) +
        ∑ j, a j ^ 2 / 2 * ∑ i, (ε + if i = j then 1 - ε else 0) := by
        have e2 : ∑ j, ∑ i, a j ^ 2 / 2 * (ε + if i = j then 1 - ε else 0) =
            ∑ i, ∑ j, a j ^ 2 / 2 * (ε + if i = j then 1 - ε else 0) := Finset.sum_comm
        simp only [Finset.mul_sum]
        rw [e2]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (1 + ((m : ℝ) - 1) * ε) * ∑ i, a i ^ 2 := by
        simp only [hrow, hcol, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

theorem main (m : ℕ) (hm : 1 ≤ m) (ψ : Fin m → E) (hψ : ∀ i, ‖ψ i‖ = 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖ ≤ ε) :
    ‖∑ i, InnerProductSpace.rankOne ℂ (ψ i) (ψ i)‖ ≤ 1 + ((m : ℝ) - 1) * ε := by
  set K : ℝ := 1 + ((m : ℝ) - 1) * ε with hK
  have hK0 : 0 ≤ K := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_nonneg (sub_nonneg.2 this) hε0
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun x => ?_
  set A : E →L[ℂ] E := ∑ i, InnerProductSpace.rankOne ℂ (ψ i) (ψ i) with hA
  set c : Fin m → ℂ := fun i => inner ℂ (ψ i) x with hc
  have hAx : ∀ y : E, A y = ∑ i, inner ℂ (ψ i) y • ψ i := by
    intro y
    simp [hA, InnerProductSpace.rankOne_apply]
  -- `⟨x, A x⟩ = ∑ |c_i|²`
  have h1 : ∑ i, ‖c i‖ ^ 2 ≤ ‖x‖ * ‖A x‖ := by
    have : inner ℂ x (A x) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hAx, inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, ← inner_conj_symm x (ψ i)]
      simp only [hc]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have h2 : ‖inner ℂ x (A x)‖ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm x (A x)
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)] at h2
    exact h2
  -- `‖A x‖² ≤ ∑∑ |c_i||c_j||⟨ψ_i,ψ_j⟩|`
  have h2 : ‖A x‖ ^ 2 ≤ ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * ‖inner ℂ (ψ i) (ψ j)‖ := by
    have e : inner ℂ (A x) (A x) = ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * inner ℂ (ψ i) (ψ j) := by
      rw [hAx x, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
      simp only [hc]
      ring
    have : ‖A x‖ ^ 2 = ‖inner ℂ (A x) (A x)‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [this, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp
  have h3 := quad_bound m (fun i => ‖c i‖) (fun i j => ‖inner ℂ (ψ i) (ψ j)‖) ε hε0
    (fun i => norm_nonneg _) (fun i => by
      rw [inner_self_eq_norm_sq_to_K]; simp [hψ i]) hε
  have h4 : ‖A x‖ ^ 2 ≤ K * (‖x‖ * ‖A x‖) :=
    h2.trans (h3.trans (mul_le_mul_of_nonneg_left h1 hK0))
  by_cases hz : ‖A x‖ = 0
  · rw [hz]; exact mul_nonneg hK0 (norm_nonneg _)
  · have hpos : 0 < ‖A x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have : ‖A x‖ * ‖A x‖ ≤ (K * ‖x‖) * ‖A x‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

end QTimeLock.Cor52

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (m : ℕ) (hm : 1 ≤ m) (ψ : Fin m → E) (hψ : ∀ i, ‖ψ i‖ = 1) (ε : ℝ)
    (hε : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖ ≤ ε) :
    ‖∑ i, InnerProductSpace.rankOne ℂ (ψ i) (ψ i)‖ ≤ 1 + ((m : ℝ) - 1) * ε := by
  by_cases h : 0 ≤ ε
  · exact QTimeLock.Cor52.main m hm ψ hψ ε h hε
  · -- then `m = 1`
    have hm1 : m = 1 := by
      by_contra hne
      have h2 : 2 ≤ m := by omega
      have := hε ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
      exact h ((norm_nonneg _).trans this)
    subst hm1
    have := QTimeLock.Cor52.main 1 le_rfl ψ hψ 0 le_rfl (fun i j hij => absurd (Subsingleton.elim i j) hij)
    simpa using this
