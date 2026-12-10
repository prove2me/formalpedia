-- Prove2me | solution 1 for GlobalTheory.Poinc.int_matrix_rat_kernel_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:47:21.574563+00:00
-- url     : https://prove2.me/submissions/3f5c66bd-0e8a-41bd-8429-06270515db0f

import Mathlib
open Matrix

theorem solution {ι I : Type} [Fintype ι] [Fintype I] (A : Matrix ι I ℤ)
    (hA : ∀ x, A *ᵥ x = 0 → x = 0) (x : I → ℚ) (hx : A.map (Int.cast : ℤ → ℚ) *ᵥ x = 0) : x = 0 := by
  classical
  obtain ⟨D, hD, z, hz⟩ : ∃ D : ℕ, 0 < D ∧ ∃ z : I → ℤ, ∀ k, (z k : ℚ) = D * x k := by
    refine ⟨∏ k, (x k).den, Finset.prod_pos (fun k _ => (x k).den_pos), fun k => (x k).num * ∏ j ∈ Finset.univ.erase k, ((x j).den : ℤ), fun k => ?_⟩
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ((x k).den : ℚ)) (Finset.mem_univ k)]
    have : (x k) * (x k).den = (x k).num := Rat.mul_den_eq_num (x k)
    calc ((x k).num : ℚ) * ∏ j ∈ Finset.univ.erase k, ((x j).den : ℚ)
        = ((x k) * (x k).den) * ∏ j ∈ Finset.univ.erase k, ((x j).den : ℚ) := by rw [this]
      _ = _ := by ring
  have hzv : A *ᵥ z = 0 := by
    have h1 : (fun i => ((A *ᵥ z) i : ℚ)) = (A.map (Int.cast : ℤ → ℚ)) *ᵥ (fun k => (z k : ℚ)) := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    have h2 : (fun k => (z k : ℚ)) = (D : ℚ) • x := by funext k; simp [hz]
    have h3 : (fun i => ((A *ᵥ z) i : ℚ)) = 0 := by
      rw [h1, h2, Matrix.mulVec_smul, hx, smul_zero]
    funext i
    have := congrFun h3 i
    simpa using this
  have hz0 := hA z hzv
  funext k
  have := hz k
  rw [hz0] at this
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp at this
  first
  | (rcases this with h | h
     · exact absurd h hD'
     · simpa using h.symm)
  | (rcases this with h | h <;> simp_all)
