-- Prove2me | solution 1 for Gram.MatrixProof.zero_matrix
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:38:43.921452+00:00
-- url     : https://prove2.me/submissions/bf717b50-4cde-4cef-ab99-ae29bd9bfcab

import Mathlib
import Definitions.hex_35.hex_3c.Def_GramFrameMatrixModel
set_option autoImplicit false
open Gram.MatrixProof
open Finset

namespace Gram.MatrixProof.ZeroM
variable {I : Type} [Fintype I] {S : Type} [Fintype S]

theorem main (k : ℕ) (hk : 2 ≤ k) (p : S → ℝ) (X : S → I → ℝ)
    (h : WithMatrix (0 : Mat I) p X) : Gram.energy (2*k) p X = 0 := by
  obtain ⟨hp, _, hf⟩ := h
  have hform : ∀ x, Gram.form 2 p X x = 0 := by
    intro x
    rw [hf x]
    simp [bil, act, Gram.dot]
  unfold Gram.energy
  apply Finset.sum_eq_zero
  intro s _
  have h2 := hform (X s)
  unfold Gram.form at h2
  have hnn : ∀ t ∈ (Finset.univ : Finset S), 0 ≤ p t * Gram.dot (X t) (X s) ^ 2 :=
    fun t _ => mul_nonneg (hp t) (sq_nonneg _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h2
  have : Gram.form (2*k) p X (X s) = 0 := by
    unfold Gram.form
    apply Finset.sum_eq_zero
    intro t ht
    have e := h3 t ht
    have : 2 * k = 2 + (2*k-2) := by omega
    rw [this, pow_add, ← mul_assoc, e, zero_mul]
  rw [this, mul_zero]
end Gram.MatrixProof.ZeroM

theorem solution {I : Type} [Fintype I] {S : Type} [Fintype S]
    (k : ℕ) (hk : 2 ≤ k) (p : S → ℝ) (X : S → I → ℝ)
    (h : Gram.MatrixProof.WithMatrix (0 : Gram.MatrixProof.Mat I) p X) :
    Gram.energy (2*k) p X = 0 :=
  Gram.MatrixProof.ZeroM.main k hk p X h
