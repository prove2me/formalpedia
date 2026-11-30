-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_tilted_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:51:36.437151+00:00
-- url     : https://prove2.me/submissions/d0a35e17-5dbb-4b16-a3e8-4bfed8c417d4

import Mathlib
import Theorems.hex_20.hex_d2.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_weak_duality

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (η ρ : ℝ) (hη : 0 < η)
    (hρ : ∑ j, (q j * Real.exp (v j / η) / ∑ k, q k * Real.exp (v k / η)) *
      Real.log ((q j * Real.exp (v j / η) / ∑ k, q k * Real.exp (v k / η)) / q j) = ρ) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
      (η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η))) := by
  set Z := ∑ k, q k * Real.exp (v k / η) with hZ
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hq.2; simp at this
  have hZpos : 0 < Z := by
    obtain ⟨j0⟩ := hn
    exact Finset.sum_pos (fun j _ => mul_pos (hqpos j) (Real.exp_pos _)) ⟨j0, Finset.mem_univ _⟩
  set p : Fin n → ℝ := fun j => q j * Real.exp (v j / η) / Z with hp
  have hppos : ∀ j, 0 < p j := fun j => div_pos (mul_pos (hqpos j) (Real.exp_pos _)) hZpos
  have hpS : p ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => (hppos j).le, ?_⟩
    simp only [p, ← Finset.sum_div, ← hZ]; exact div_self hZpos.ne'
  have hlog : ∀ j, Real.log (p j / q j) = v j / η - Real.log Z := by
    intro j
    have : p j / q j = Real.exp (v j / η) / Z := by
      simp only [p]; field_simp [(hqpos j).ne']
    rw [this, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hKL : ∑ j, p j * Real.log (p j / q j) = (∑ j, p j * v j) / η - Real.log Z := by
    simp only [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpS.2, one_mul]
    rw [Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨⟨p, ⟨hpS, le_of_eq hρ⟩, ?_⟩, ?_⟩
  · show ∑ j, p j * v j = η * ρ + η * Real.log Z
    rw [← hρ, hKL]; field_simp; ring
  · rintro _ ⟨x, hx, rfl⟩
    exact RobustOpt2009.RobustMDP.RobustDP.entropy_weak_duality q hq hqpos ρ η hη v x hx
