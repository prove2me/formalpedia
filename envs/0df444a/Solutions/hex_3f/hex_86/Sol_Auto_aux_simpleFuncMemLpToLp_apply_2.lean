-- Prove2me | solution 2 for Auto.aux_simpleFuncMemLpToLp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:48.108029+00:00
-- url     : https://prove2.me/submissions/07fa917c-12fd-4179-8077-9520a64898d7

module
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Complex.HadamardThreeLines Real Filter Topology ENNReal Asymptotics Set Metric
  MeromorphicOn
open scoped BigOperators
open Auto
theorem solution {X : Type*} [MeasurableSpace X]
    (p : ℝ≥0∞) (μ : Measure X) (f : SimpleFunc X ℂ)
    (hf : MemLp (f : X → ℂ) p μ) :
    aux_simpleFuncMemLpToLp p μ ⟨f, hf⟩ = hf.toLp f := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
