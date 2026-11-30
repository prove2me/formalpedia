-- Prove2me | solution 1 for XiZeros.mul_eq_zero_of_ne_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:47:00.268588+00:00
-- url     : https://prove2.me/submissions/d1b57ad3-f6c2-4d7e-b587-8673ad6dafdc

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros

set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros
namespace XiZeros
theorem _root_.solution {a b : ℂ} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  cases mul_eq_zero.mp hab with
  | inl h => exact absurd h ha
  | inr h => exact h
end XiZeros
