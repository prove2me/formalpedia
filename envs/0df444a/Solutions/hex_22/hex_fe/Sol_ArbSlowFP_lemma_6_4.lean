-- Prove2me | solution 1 for ArbSlowFP.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:48:31.032709+00:00
-- url     : https://prove2.me/submissions/580cf839-0bcd-4533-86cb-24219bb968f0

import Mathlib
import Definitions.hex_35.hex_8b.Def_ArbSlowFP_tblD

section
open Matrix

namespace ArbSlowFP.Dev.L64

theorem BN (w : ℕ) : shiftB w * shiftN w = 1 - shiftB w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, shiftN, shiftB, Matrix.of_apply]
  by_cases h : (j : ℕ) + 1 < w
  · rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, h⟩ : Fin w)]
    · simp only [if_true]
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with h1 | h1 | h1
      · have : i ≠ j := fun e => by simp [e] at h1
        simp [this, Nat.not_le.mpr h1, Nat.not_le.mpr (by omega : (i : ℕ) < j + 1)]
      · have : i = j := Fin.ext h1
        subst this; simp
      · have : i ≠ j := fun e => by simp [e] at h1
        have e1 : (j : ℕ) + 1 ≤ i := h1
        have e2 : (i : ℕ) - j = ((i : ℕ) - (j + 1)) + 1 := by omega
        simp [this, Nat.le_of_lt h1, e1, e2, pow_succ]
    · intro b _ hb
      have : ¬ ((b : ℕ) = (j : ℕ) + 1) := fun e => hb (Fin.ext e)
      simp [this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · have : (j : ℕ) + 1 = w := by omega
      by_cases hij : i = j
      · subst hij; simp
      · have : ¬ (j : ℕ) ≤ i := by
          intro hle; have := i.2; have := j.2; omega
        simp [hij, this]
    · intro b _
      have : ¬ ((b : ℕ) = (j : ℕ) + 1) := by have := b.2; omega
      simp [this]

theorem rowN {w : ℕ} {ρ : Type*} [Fintype ρ] (r : Fin w → ℚ) (N : Matrix (Fin w) (Fin w) ℚ) :
    (Matrix.of fun (_ : ρ) j => r j) * N = Matrix.of fun _ j => (r ᵥ* N) j := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

end ArbSlowFP.Dev.L64

namespace ArbSlowFP

theorem chk_lemma_6_4 {k : ℕ} {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (Pa : Parent k ι) (H : ℚ) (τ : ℕ) (c δ : ℚ) (M : Matrix ρ (Fin (k + 1)) ℚ)
    (J : Matrix ρ ρ ℚ) (P : Matrix (ι ⊕ Unit) ρ ℚ) :
    let G := liftG Pa.GO P J
    let ζ := Pa.zeta H τ c
    let U := Matrix.fromRows (Pa.S H τ c δ) (resetV ζ J M)
    let XM := Matrix.fromRows (Pa.X τ) M
    ((P * M = Pa.D H τ c δ ∧ Pᵀ * Pa.X τ = resetQ ζ J M) ↔ U + G * XM = U * shiftT (k + 1)) ∧
    ((P * M = Pa.D H τ c δ ∧ Pᵀ * Pa.X τ = resetQ ζ J M) ↔ G * XM = U * shiftN (k + 1)) := by
  intro G ζ U XM
  have hT : U * shiftT (k + 1) = U + U * shiftN (k + 1) := by
    simp [shiftT, Matrix.mul_add]
  have h2 : (P * M = Pa.D H τ c δ ∧ Pᵀ * Pa.X τ = resetQ ζ J M) ↔
      G * XM = U * shiftN (k + 1) := by
    have hG : G * XM = Matrix.fromRows (Pa.GO * Pa.X τ + P * M)
        (-Pᵀ * Pa.X τ + (J - Jᵀ) * M) := by
      simp only [G, XM, liftG]
      rw [Matrix.fromBlocks_mul_fromRows]
    have hU : U * shiftN (k + 1) = Matrix.fromRows (Pa.S H τ c δ * shiftN (k + 1))
        (resetV ζ J M * shiftN (k + 1)) := by
      simp only [U]; rw [Matrix.fromRows_mul]
    rw [hG, hU, Matrix.fromRows_inj.eq_iff]
    have e1 : (Pa.GO * Pa.X τ + P * M = Pa.S H τ c δ * shiftN (k + 1)) ↔ P * M = Pa.D H τ c δ := by
      have : Pa.D H τ c δ = Pa.S H τ c δ * shiftN (k + 1) - Pa.GO * Pa.X τ := by
        simp only [Parent.D, Parent.Smid, shiftT, Matrix.mul_add, Matrix.mul_one]
        abel
      rw [this, eq_sub_iff_add_eq]
      exact ⟨fun h => by rw [← h]; abel, fun h => by rw [← h]; abel⟩
    have eV : resetV ζ J M * shiftN (k + 1) =
        (Matrix.of fun (_ : ρ) j => (ζ ᵥ* shiftB (k + 1) ᵥ* shiftN (k + 1)) j) -
          Jᵀ * M * (1 - shiftB (k + 1)) := by
      unfold resetV
      rw [Matrix.sub_mul, Dev.L64.rowN, Matrix.mul_assoc (Jᵀ * M), Dev.L64.BN]
    have e2 : (-Pᵀ * Pa.X τ + (J - Jᵀ) * M = resetV ζ J M * shiftN (k + 1)) ↔
        Pᵀ * Pa.X τ = resetQ ζ J M := by
      have hv : (ζ ᵥ* shiftB (k + 1)) ᵥ* shiftN (k + 1) = ζ - ζ ᵥ* shiftB (k + 1) := by
        rw [Matrix.vecMul_vecMul, Dev.L64.BN, Matrix.vecMul_sub, Matrix.vecMul_one]
      have : resetQ ζ J M = (J - Jᵀ) * M - resetV ζ J M * shiftN (k + 1) := by
        rw [eV, hv]
        unfold resetQ
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
        ring
      rw [this, Matrix.neg_mul]
      constructor
      · intro h; rw [eq_sub_iff_add_eq, ← h]; abel
      · intro h; rw [h]; abel
    rw [e1, e2]
  refine ⟨?_, h2⟩
  rw [h2, hT]
  exact (add_right_inj U).symm

end ArbSlowFP
end

theorem solution : type_of% @ArbSlowFP.chk_lemma_6_4 := @ArbSlowFP.chk_lemma_6_4
