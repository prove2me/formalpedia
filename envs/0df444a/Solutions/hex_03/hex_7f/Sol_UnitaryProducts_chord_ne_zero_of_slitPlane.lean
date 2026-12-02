-- Prove2me | solution 1 for UnitaryProducts.chord_ne_zero_of_slitPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:56.044017+00:00
-- url     : https://prove2.me/submissions/1316ab99-d1df-4142-9135-4fcde927cdb3

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_11.hex_b1.Thm_UnitaryProducts_Prose_chord_mem_slitPlane

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open MeasureTheory Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 + t • (z - 1) ≠ 0 := by
  exact Complex.slitPlane_ne_zero (Prose.chord_mem_slitPlane hz ht)
end UnitaryProducts
