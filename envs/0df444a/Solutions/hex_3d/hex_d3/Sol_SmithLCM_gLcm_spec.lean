-- Prove2me | solution 1 for SmithLCM.gLcm_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:49.512581+00:00
-- url     : https://prove2.me/submissions/2e1d5aeb-9c0a-47e1-bb1a-8130ad258331

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℚ) / m = ∑ d ∈ Nat.divisors m, gLcm d := by
  have h : ∀ n, 0 < n →
      ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * (1 / x.2) = gLcm n :=
    fun _ _ => rfl
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℚ)
    (f := gLcm) (g := fun n => (1 : ℚ) / n)).mpr h m (by omega)).symm
end SmithLCM
