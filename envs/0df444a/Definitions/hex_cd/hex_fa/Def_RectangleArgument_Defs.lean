-- Prove2me | Definitions.hex_cd.hex_fa.Def_RectangleArgument_Defs
-- name    : RectangleArgument_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:01:16.231608+00:00
-- url     : https://prove2.me/theorems/cdfac8b7-e985-558e-826d-8bc0a9fed093
-- title:
--   Positively oriented rectangle boundary integral
-- statement:
--   Define the oriented sum of the four edge integrals of a complex function around a rectangle with opposite corners $z$ and $w$. This is the contour-integral normalization used by the meromorphic argument-principle components.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: RectangleArgument.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
namespace RectangleArgument
/-- The positively oriented boundary integral over the rectangle with opposite
corners `z` and `w`, in the same normal form as Mathlib's rectangle theorems. -/
def boundaryIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x in z.re..w.re, F (x + z.im * Complex.I)) -
      (∫ x in z.re..w.re, F (x + w.im * Complex.I)) +
    Complex.I • (∫ y in z.im..w.im, F (w.re + y * Complex.I)) -
      Complex.I • (∫ y in z.im..w.im, F (z.re + y * Complex.I))
end RectangleArgument


