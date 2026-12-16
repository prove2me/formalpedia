-- Prove2me | solution 1 for Liu2026.frame_proj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:22:14.804522+00:00
-- url     : https://prove2.me/submissions/e74e88d3-493a-4169-a6ed-e57dab5e4d09

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) :
    IsRankProj 2 (Q * Qᴴ) := by
  have hQ' : Qᴴ * Q = 1 := hQ
  refine ⟨Matrix.isHermitian_mul_conjTranspose_self Q, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ', Matrix.one_mul]
  · open scoped ComplexOrder in rw [Matrix.rank_self_mul_conjTranspose]
    apply le_antisymm (Matrix.rank_le_width Q)
    have := Matrix.rank_mul_le_right Qᴴ Q
    rw [hQ', Matrix.rank_one, Fintype.card_fin] at this
    exact this

end Liu2026

