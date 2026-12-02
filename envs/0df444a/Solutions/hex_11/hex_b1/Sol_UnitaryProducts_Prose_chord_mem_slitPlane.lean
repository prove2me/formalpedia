-- Prove2me | solution 1 for UnitaryProducts.Prose.chord_mem_slitPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:08.212123+00:00
-- url     : https://prove2.me/submissions/1d6c9479-ca5b-47c4-b4aa-15f181d2db1c

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 + u • (z - 1) ∈ Complex.slitPlane := by
  have hz' : 1 + (z - 1) ∈ Complex.slitPlane := by convert hz using 1; ring
  exact StarConvex.add_smul_mem Complex.starConvex_one_slitPlane hz' hu.1 hu.2
end UnitaryProducts.Prose
