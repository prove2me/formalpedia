-- Prove2me | solution 1 for IDPDilation.zero_matrix_idp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:04:18.330169+00:00
-- url     : https://prove2.me/submissions/386002ce-7fb5-4ddb-9967-6cff110e1d99

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise
open FourBlockIP.FPT

theorem solution (m n M : ℕ) (b : Fin m → ℤ) :
    HasIDP ((M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (((0 : Matrix (Fin m) (Fin n) ℤ) i j : ℤ) : ℝ) * x j) = castVec b}) := by
  classical
  set P : Set (Fin n → ℝ) := {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (((0 : Matrix (Fin m) (Fin n) ℤ) i j : ℤ) : ℝ) * x j) = castVec b} with hP
  have hPmem : ∀ x, x ∈ P ↔ (∀ j, 0 ≤ x j) ∧ (0 : Fin m → ℝ) = castVec b := by
    intro x
    simp only [hP, Set.mem_ofPred_eq, Matrix.zero_apply, Int.cast_zero, zero_mul,
      Finset.sum_const_zero]
    rfl
  intro k x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_smul_set.mp hx
  obtain ⟨p, hp, hyp⟩ := Set.mem_smul_set.mp hy
  have hb : (0 : Fin m → ℝ) = castVec b := ((hPmem p).mp hp).2
  have hp0 := ((hPmem p).mp hp).1
  have h0P : (0 : Fin n → ℝ) ∈ P := (hPmem 0).mpr ⟨fun j => le_rfl, hb⟩
  have h0S : (0 : Fin n → ℝ) ∈ (M : ℝ) • P := Set.mem_smul_set.mpr ⟨0, h0P, smul_zero _⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩
    have : castVec x = 0 := by rw [← hxy]; simp
    funext j
    have := congrFun this j
    simp only [castVec, Pi.zero_apply, Int.cast_eq_zero] at this
    simp [this]
  · -- one copy of x and k-1 zeros
    have hxnn : ∀ j, (0 : ℝ) ≤ castVec x j := by
      intro j
      rw [← hxy, ← hyp]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hp0 j))
    have hxS : castVec x ∈ (M : ℝ) • P := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · have : castVec x = 0 := by
          rw [← hxy, ← hyp, hM]; simp
        rw [this]; exact h0S
      · refine Set.mem_smul_set.mpr ⟨(M : ℝ)⁻¹ • castVec x, (hPmem _).mpr ⟨fun j => ?_, hb⟩, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hxnn j)
        · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
    refine ⟨fun j => if (j : ℕ) = 0 then x else 0, fun j => ?_, ?_⟩
    · by_cases hj : (j : ℕ) = 0
      · simp only [hj, if_true]; exact hxS
      · simp only [hj, if_false]
        have : castVec (0 : Fin n → ℤ) = 0 := by funext i; simp [castVec]
        rw [this]; exact h0S
    · rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h; exact hj (Fin.ext h)
      · simp
