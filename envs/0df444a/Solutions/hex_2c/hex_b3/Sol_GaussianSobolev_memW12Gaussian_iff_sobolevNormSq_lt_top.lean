-- Prove2me | solution 1 for GaussianSobolev.memW12Gaussian_iff_sobolevNormSq_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:45.526987+00:00
-- url     : https://prove2.me/submissions/1c27aeb7-5a15-4700-b9b8-69fa17555e81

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
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ}
    {γ : Measure (E n)} :
    MemW12Gaussian n f γ ↔
      GaussianSobolevNormSq n f γ < ⊤ ∧
      AEStronglyMeasurable f γ ∧
      AEStronglyMeasurable (fun x ↦ fderiv ℝ f x) γ := by
  simp only [MemW12Gaussian, GaussianSobolevNormSq, MemLp]
  -- Use: eLpNorm (‖g ·‖) p μ = eLpNorm g p μ
  have heq : eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ = eLpNorm (fun x ↦ fderiv ℝ f x) 2 γ :=
    MeasureTheory.eLpNorm_norm (fun x ↦ fderiv ℝ f x)
  rw [heq]
  constructor
  · rintro ⟨⟨hf_meas, hf_norm⟩, hdf_meas, hdf_norm⟩
    refine ⟨?_, hf_meas, hdf_meas⟩
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hf_norm, ENNReal.pow_lt_top hdf_norm⟩
  · rintro ⟨hsum, hf_meas, hdf_meas⟩
    have ⟨h1, h2⟩ := ENNReal.add_lt_top.mp hsum
    refine ⟨⟨hf_meas, ?_⟩, hdf_meas, ?_⟩
    · exact (ENNReal.pow_lt_top_iff.mp h1).resolve_right (by decide)
    · exact (ENNReal.pow_lt_top_iff.mp h2).resolve_right (by decide)
end GaussianSobolev
