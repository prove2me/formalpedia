-- Prove2me | solution 1 for Redheffer.fila_inversa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:07.014931+00:00
-- url     : https://prove2.me/submissions/b8cde38f-97c3-4496-b8a0-8dc76f57d071

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_7e.hex_f0.Thm_Redheffer_det_zeta
import Theorems.hex_1b.hex_43.Thm_Redheffer_vecMul_mu_zeta

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) :
    murow N = Matrix.vecMul (fun k => if k = (0 : Fin (N + 1)) then (1 : ℤ) else 0)
      (zeta (N + 1))⁻¹ := by
  have hunit : IsUnit (zeta (N + 1)).det := det_zeta (N + 1) ▸ isUnit_one
  have step : Matrix.vecMul (Matrix.vecMul (murow N) (zeta (N + 1))) (zeta (N + 1))⁻¹
      = Matrix.vecMul (fun k => if k = (0 : Fin (N + 1)) then (1 : ℤ) else 0) (zeta (N + 1))⁻¹ := by
    rw [vecMul_mu_zeta]
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one] at step
  exact step
end Redheffer
