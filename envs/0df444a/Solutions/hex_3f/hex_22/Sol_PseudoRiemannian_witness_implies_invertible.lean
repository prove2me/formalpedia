-- Prove2me | solution 1 for PseudoRiemannian.witness_implies_invertible
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T05:56:04.144624+00:00
-- url     : https://prove2.me/submissions/cd3f530f-3c8a-442e-923b-3d1fbd4d7b66

import Mathlib
import Definitions.hex_2b.hex_8f.Def_PseudoRiemannian

open PseudoRiemannian Matrix
open scoped ContDiff

set_option autoImplicit false

theorem solution {n : ℕ} {g : Spc n → Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hs : IsSignVec s) {x : Spc n} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) (hcong : Bᵀ * g x * B = Matrix.diagonal s) :
    IsUnit (g x).det := by
  have hprod : (∏ i, s i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rcases hs i with hi | hi <;> norm_num [hi]
  have hdet : (g x).det * B.det ^ 2 = ∏ i, s i := by
    rw [← Matrix.det_diagonal, ← hcong, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  have hBsq : B.det ^ 2 ≠ 0 := pow_ne_zero 2 (isUnit_iff_ne_zero.mp hB)
  rw [isUnit_iff_ne_zero, (eq_div_iff hBsq).2 hdet]
  exact div_ne_zero hprod hBsq
