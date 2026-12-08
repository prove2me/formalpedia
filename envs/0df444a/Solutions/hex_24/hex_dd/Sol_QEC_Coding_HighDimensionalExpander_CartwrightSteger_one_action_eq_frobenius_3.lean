-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.one_action_eq_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:57:42.899922+00:00
-- url     : https://prove2.me/submissions/1fb4c593-6a8d-4463-9cb3-a00d2657f883

import Definitions.hex_69.hex_a6.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebra
import Mathlib.Algebra.SkewMonoidAlgebra.Support
import Mathlib.Algebra.Ring.Action.End
import Definitions.hex_fd.hex_1b.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Integral_SkewRing
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem solution
    (P : BasePrime) (r : Rank)
    (c : ConstantExtension P r) :
    Multiplicative.ofAdd (1 : ℤ) • c = constantFrobenius P r c := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold constantFrobenius; first | rfl | simp_all | ring | omega | grind | aesop)
