-- Prove2me | solution 1 for GlobalTheory.TorFin.RightTr.isSkew_smul
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T11:24:09.782496+00:00
-- url     : https://prove2.me/submissions/850c758f-a34f-4d82-b757-f39bfa0b7124

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad

set_option autoImplicit false
open Matrix
open scoped ContDiff

open Matrix GlobalTheory.TorFin
open scoped ContDiff
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}

theorem solution {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSkew J Z) (t : ℝ) :
    IsSkew J (t • Z) := by
  rw [GlobalTheory.TorFin.IsSkew] at hZ ⊢
  calc
    (t • Z)ᴴ * J + J * (t • Z) = t • (Zᴴ * J + J * Z) := by
      simp [Matrix.conjTranspose_smul]
    _ = 0 := by rw [hZ, smul_zero]

#print axioms solution
