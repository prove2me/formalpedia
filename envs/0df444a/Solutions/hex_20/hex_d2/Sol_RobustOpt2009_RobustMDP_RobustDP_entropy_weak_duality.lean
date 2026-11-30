-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:50.216999+00:00
-- url     : https://prove2.me/submissions/3b97d365-e612-4243-b55f-32e86364f042

import Mathlib
import Theorems.hex_b8.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_model_admissible

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ η : ℝ) (hη : 0 < η) (v : Fin n → ℝ) :
    ∀ p ∈ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ},
      ∑ j, p j * v j ≤ η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η)) := by
  intro p ⟨hp, hpρ⟩
  set w : Fin n → ℝ := fun j => v j / η
  set Z := ∑ j, q j * Real.exp (w j) with hZ
  -- n is positive since p sums to 1
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2; simp at this
  have hZpos : 0 < Z := by
    obtain ⟨j0⟩ := hn
    exact Finset.sum_pos (fun j _ => mul_pos (hqpos j) (Real.exp_pos _)) ⟨j0, Finset.mem_univ _⟩
  set r : Fin n → ℝ := fun j => q j * Real.exp (w j) / Z
  have hrpos : ∀ j, 0 < r j := fun j => div_pos (mul_pos (hqpos j) (Real.exp_pos _)) hZpos
  have hr : r ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => (hrpos j).le, ?_⟩
    simp only [r, ← Finset.sum_div, ← hZ]; exact div_self hZpos.ne'
  have hKL := (RobustOpt2009.RobustMDP.RobustDP.entropy_model_admissible r hr hrpos 0).1 p hp
  have term : ∀ j, p j * Real.log (p j / r j) =
      p j * Real.log (p j / q j) - p j * w j + p j * Real.log Z := by
    intro j
    rcases eq_or_lt_of_le (hp.1 j) with h0 | h0
    · rw [← h0]; ring
    · have hlr : Real.log (r j) = Real.log (q j) + w j - Real.log Z := by
        simp only [r]
        rw [Real.log_div (mul_pos (hqpos j) (Real.exp_pos _)).ne' hZpos.ne',
          Real.log_mul (hqpos j).ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [Real.log_div h0.ne' (hrpos j).ne', Real.log_div h0.ne' (hqpos j).ne', hlr]; ring
  have hsum : ∑ j, p j * Real.log (p j / r j) =
      ∑ j, p j * Real.log (p j / q j) - ∑ j, p j * w j + Real.log Z := by
    rw [Finset.sum_congr rfl fun j _ => term j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp.2, one_mul]
  have h1 : ∑ j, p j * w j ≤ ρ + Real.log Z := by linarith
  have h2 : ∑ j, p j * v j = η * ∑ j, p j * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w]; field_simp
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]
