-- Prove2me | Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
-- name    : SLT_GaussianSobolevDense_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:08:53.750463+00:00
-- url     : https://prove2.me/theorems/0cb93a63-9561-554f-a190-fbb7c1e0e804
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
namespace GaussianSobolev
variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
instance : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
instance stdGaussianE_isOpenPosMeasure : (stdGaussianE n).IsOpenPosMeasure := by
  unfold stdGaussianE GaussianMeasure.stdGaussianPi
  apply Continuous.isOpenPosMeasure_map
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.surjective
noncomputable def GaussianSobolevNormSq (n : ℕ) (f : E n → ℝ)
    (γ : Measure (E n)) : ℝ≥0∞ :=
  eLpNorm f 2 γ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ ^ 2
noncomputable def GaussianSobolevNorm (n : ℕ) (f : E n → ℝ)
    (γ : Measure (E n)) : ℝ≥0∞ :=
  (GaussianSobolevNormSq n f γ) ^ (1/2 : ℝ)
def MemW12Gaussian (n : ℕ) (f : E n → ℝ) (γ : Measure (E n)) : Prop :=
  MemLp f 2 γ ∧ MemLp (fun x ↦ fderiv ℝ f x) 2 γ
noncomputable def smoothCutoff : ℝ → ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun 2
noncomputable def smoothCutoffR (R : ℝ) (x : E n) : ℝ :=
  smoothCutoff (‖x‖ / R)
noncomputable def stdMollifierKernel (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (-1 / (1 - x^2)) else 0
noncomputable def stdMollifierConst : ℝ :=
  (∫ x in Set.Ioo (-1 : ℝ) 1, stdMollifierKernel x)⁻¹
noncomputable def stdMollifier (x : ℝ) : ℝ :=
  stdMollifierConst * stdMollifierKernel x
noncomputable def stdMollifierEps (ε : ℝ) (x : ℝ) : ℝ :=
  ε⁻¹ * stdMollifier (x / ε)
noncomputable def stdMollifierPi (n : ℕ) (ε : ℝ) (x : E n) : ℝ :=
  ∏ i, stdMollifierEps ε (x i)
noncomputable def mollify (ε : ℝ) (f : E n → ℝ) (x : E n) : ℝ :=
  ∫ y, f (x - y) * stdMollifierPi n ε y
def W12Gaussian (n : ℕ) (γ : Measure (E n)) : Set (E n → ℝ) :=
  {f | MemW12Gaussian n f γ}
def SmoothCompactSupport (n : ℕ) : Set (E n → ℝ) :=
  {f | ContDiff ℝ ⊤ f ∧ HasCompactSupport f}
end GaussianSobolev


