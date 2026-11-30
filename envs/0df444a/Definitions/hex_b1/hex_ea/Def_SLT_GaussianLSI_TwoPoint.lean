-- Prove2me | Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
-- name    : SLT_GaussianLSI_TwoPoint
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:56:36.886409+00:00
-- url     : https://prove2.me/theorems/b1ea9d42-f3e9-5234-ae52-944f2605617a
-- title:
--   Two Point
-- statement:
--   Definitions and structural lemmas for Two Point, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
namespace LogSobolev
def gPlus (t : ℝ) : ℝ := (1 + t) * log (1 + t)
def gMinus (t : ℝ) : ℝ := (1 - t) * log (1 - t)
def phi (t : ℝ) : ℝ := gPlus t + gMinus t
def rothausDefect (t : ℝ) : ℝ := 2 - 2 * sqrt (1 - t^2) - phi t
def sqrtTerm (t : ℝ) : ℝ := 2 - 2 * sqrt (1 - t^2)
end LogSobolev
end


