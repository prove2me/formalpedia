-- Prove2me | solution 1 for BuenoPerez2026.lap_mul_compl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:07:07.723664+00:00
-- url     : https://prove2.me/submissions/1df0b509-00db-4395-b047-14f2e989f83c

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ * Gᶜ.lapMatrix ℝ = (n : ℝ) • G.lapMatrix ℝ - G.lapMatrix ℝ * G.lapMatrix ℝ := by
  have hadd : G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun _ _ => (1 : ℝ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      have hd := G.degree_compl i
      have hlt := G.degree_lt_card_verts i
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hd] at hlt ⊢
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h, SimpleGraph.adjMatrix_apply]
      by_cases hadj : G.Adj i j <;> simp [hadj, h]
  have hc := eq_sub_of_add_eq' hadd
  have hJ : G.lapMatrix ℝ * Matrix.of (fun _ _ => (1:ℝ)) = 0 := by
    ext i j
    have := congrFun (G.lapMatrix_mulVec_const_eq_zero (R := ℝ)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rw [hc, Matrix.mul_sub, Matrix.mul_sub, hJ, Matrix.mul_smul, Matrix.mul_one, sub_zero]


