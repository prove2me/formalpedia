-- Prove2me | solution 1 for SymBreakQGT.lemma_H_3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:39:09.571146+00:00
-- url     : https://prove2.me/submissions/0c11acd8-16b4-4b1d-9211-8f237e94289e

import Mathlib.Analysis.Matrix.Order

open Matrix
open scoped ComplexOrder

theorem solution {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℂ) (N : Matrix n n ℂ) (hM : M.PosDef) (hN : N.PosDef) (Y : Matrix m n ℂ) :
    (M - Y * N * Yᴴ).PosSemidef ↔ (N⁻¹ - Yᴴ * M⁻¹ * Y).PosSemidef := by
  let _ := hM.isUnit.invertible
  let _ := hN.isUnit.invertible
  let _ := hN.inv.isUnit.invertible
  -- Take the two Schur complements of the same Hermitian block matrix.
  have h := PosDef.fromBlocks₂₂ M Y hN.inv
  rw [inv_inv_of_invertible] at h
  exact h.symm.trans (PosDef.fromBlocks₁₁ Y N⁻¹ hM)
