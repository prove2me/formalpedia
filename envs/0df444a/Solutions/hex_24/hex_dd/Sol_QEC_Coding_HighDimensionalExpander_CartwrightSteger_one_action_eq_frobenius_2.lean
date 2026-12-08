-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.one_action_eq_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:52:51.558369+00:00
-- url     : https://prove2.me/submissions/214e6f25-9a60-4c80-a746-6e1e1d3d4aee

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
  first | rfl | exact Iff.rfl | (ext; rfl)
