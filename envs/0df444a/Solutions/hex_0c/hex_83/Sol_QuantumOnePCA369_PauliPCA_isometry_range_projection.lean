-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.isometry_range_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:45:49.092569+00:00
-- url     : https://prove2.me/submissions/14449ffd-878e-4466-bc3c-54388baf60cd

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.IQaux
theorem range_proj {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) :
    (U * Uᴴ)ᴴ = U * Uᴴ ∧ (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ ∧
      (U * Uᴴ).trace = (Fintype.card κ : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  · rw [trace_mul_comm, hU, trace_one]
end QuantumOnePCA369.PauliPCA.IQaux
open Matrix in
theorem solution :
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (U : Matrix ι κ ℂ), Uᴴ * U = 1 → (U * Uᴴ)ᴴ = U * Uᴴ ∧ (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ ∧ (U * Uᴴ).trace = (Fintype.card κ : ℂ) := by
  intro ι κ _ _ _ _ U hU
  exact QuantumOnePCA369.PauliPCA.IQaux.range_proj U hU
