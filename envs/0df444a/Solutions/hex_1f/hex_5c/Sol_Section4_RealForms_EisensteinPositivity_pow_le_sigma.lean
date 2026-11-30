-- Prove2me | solution 1 for Section4.RealForms.EisensteinPositivity.pow_le_sigma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:49.708535+00:00
-- url     : https://prove2.me/submissions/0de7d1df-8547-42df-b496-185cf3c9759a

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity
namespace Section4.RealForms.EisensteinPositivity
theorem _root_.solution (a n : ℕ) (hn : n ≠ 0) :
    n ^ a ≤ ArithmeticFunction.sigma a n := by
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.single_le_sum (fun d _ ↦ Nat.zero_le (d ^ a))
    (Nat.mem_divisors_self n hn)
end Section4.RealForms.EisensteinPositivity
