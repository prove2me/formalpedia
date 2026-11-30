-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.integralArithmeticToBuildingIntegerRing_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T15:00:42.891209+00:00
-- url     : https://prove2.me/submissions/98a599f1-ef1d-4fea-b82b-adf1886fcb08

import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.RingTheory.PowerSeries.Inverse
import Definitions.hex_71.hex_13.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Integral_Arithmetic
import Theorems.hex_5a.hex_1b.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_integralArithmetic_completion_compatibility_apply
import Theorems.hex_82.hex_ec.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_integralArithmeticToFunctionField_injective
import Theorems.hex_77.hex_72.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_functionFieldToBuildingLocalField_injective


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution (P : BasePrime) :
    Function.Injective (integralArithmeticToBuildingIntegerRing P) := by
  intro x y h
  apply integralArithmeticToFunctionField_injective P
  apply functionFieldToBuildingLocalField_injective P
  rw [← integralArithmetic_completion_compatibility_apply P x,
    ← integralArithmetic_completion_compatibility_apply P y, h]
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
