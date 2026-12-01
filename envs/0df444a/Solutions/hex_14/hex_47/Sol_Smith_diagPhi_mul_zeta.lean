-- Prove2me | solution 1 for Smith.diagPhi_mul_zeta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:43.091508+00:00
-- url     : https://prove2.me/submissions/27e4cb22-da8d-4d22-9e96-c54d77420daf

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) (d j : Fin N) :
    (diagPhi N * zeta N) d j
      = if (d : ℕ) + 1 ∣ (j : ℕ) + 1 then (Nat.totient ((d : ℕ) + 1) : ℤ) else 0 := by
  simp only [Matrix.mul_apply, diagPhi, Matrix.diagonal_apply, zeta]
  have step : (∑ x : Fin N, (if d = x then (Nat.totient ((d : ℕ) + 1) : ℤ) else 0)
        * (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then (1 : ℤ) else 0))
      = ∑ x : Fin N, (if x = d then
          (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then (Nat.totient ((d : ℕ) + 1) : ℤ) else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x = d
    · simp [h]
    · rw [if_neg h, if_neg (fun hh => h hh.symm), zero_mul]
  rw [step, Finset.sum_ite_eq' Finset.univ d]
  simp
end Smith
