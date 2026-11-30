-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.ellipsoid_row_max_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:22:56.332309+00:00
-- url     : https://prove2.me/submissions/1c58c4ea-363e-448e-b0ec-59b0e6ab1848

import Mathlib

namespace RDPERB
open Matrix

lemma form_nonneg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (z : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, z i * H i j * z j := by
  by_cases hz : z = 0
  · subst hz; simp
  · have := hH.dotProduct_mulVec_pos hz
    have e : star z ⬝ᵥ (H *ᵥ z) = ∑ i, ∑ j, z i * H i j * z j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e] at this; exact this.le

lemma symm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (i j : Fin n) : H j i = H i j := by
  have := hH.1.apply i j
  simpa using this

lemma cs {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (x y : Fin n → ℝ) :
    (∑ i, ∑ j, x i * H i j * y j) ^ 2 ≤
      (∑ i, ∑ j, x i * H i j * x j) * (∑ i, ∑ j, y i * H i j * y j) := by
  set a := ∑ i, ∑ j, y i * H i j * y j
  set b := ∑ i, ∑ j, x i * H i j * y j
  set c := ∑ i, ∑ j, x i * H i j * x j
  have hyx : ∑ i, ∑ j, y i * H i j * x j = b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [symm H hH j i]; ring
  have hq : ∀ s : ℝ, 0 ≤ a * (s * s) + 2 * b * s + c := by
    intro s
    have h0 := form_nonneg H hH (fun i => x i + s * y i)
    have e : ∑ i, ∑ j, (x i + s * y i) * H i j * (x j + s * y j) =
        c + s * b + s * (∑ i, ∑ j, y i * H i j * x j) + s * s * a := by
      simp only [c, b, a, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, hyx] at h0; nlinarith [h0]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

end RDPERB

open RDPERB in
theorem solution {n : ℕ} (q v y : Fin n → ℝ) (κ ρ : ℝ) (hρ : 0 ≤ ρ)
    (hq : ∑ j, q j = 1) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (hy : ∀ i, ∑ j, H i j * y j = v i - κ) :
    ∀ p ∈ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
        ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2},
      ∑ j, p j * v j ≤ ∑ j, q j * v j + ρ * Real.sqrt (∑ i, ∑ j, y i * H i j * y j) := by
  intro p ⟨hp, hpρ⟩
  set x : Fin n → ℝ := fun i => p i - q i
  have hx0 : ∑ i, x i = 0 := by
    simp only [x, Finset.sum_sub_distrib, hp.2, hq]; ring
  have e1 : ∑ j, p j * v j - ∑ j, q j * v j = ∑ i, ∑ j, x i * H i j * y j := by
    have : ∑ j, p j * v j - ∑ j, q j * v j = ∑ i, x i * (v i - κ) := by
      have : ∑ i, x i * (v i - κ) = ∑ i, x i * v i - κ * ∑ i, x i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hx0, mul_zero, sub_zero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [x]; ring
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hy i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc : ∑ i, ∑ j, x i * H i j * x j ≤ ρ ^ 2 := hpρ
  have hcs := cs H hH x y
  have hB := form_nonneg H hH y
  have hA := form_nonneg H hH x
  set b := ∑ i, ∑ j, x i * H i j * y j
  set A := ∑ i, ∑ j, x i * H i j * x j
  set B := ∑ i, ∑ j, y i * H i j * y j
  have h1 : b ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self b).trans (Real.abs_le_sqrt hcs)
  have h2 : Real.sqrt A ≤ ρ := by
    calc Real.sqrt A ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt hc
      _ = ρ := Real.sqrt_sq hρ
  have h3 : Real.sqrt A * Real.sqrt B ≤ ρ * Real.sqrt B :=
    mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  linarith
