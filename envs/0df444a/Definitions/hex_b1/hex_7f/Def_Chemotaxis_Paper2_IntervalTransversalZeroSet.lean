-- Prove2me | Definitions.hex_b1.hex_7f.Def_Chemotaxis_Paper2_IntervalTransversalZeroSet
-- name    : Chemotaxis_Paper2_IntervalTransversalZeroSet
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:31.462984+00:00
-- url     : https://prove2.me/theorems/b17fcc27-62c9-5cc2-80d9-efa04cca576c
-- title:
--   Positive-part differentiability and transversal zeros
-- statement:
--   The scalar positive part satisfies $r_+=\max\{r,0\}\le|r|$. If a real function $f$ is differentiable at $x$ with $f(x)=f'(x)=0$, then $f_+$ is differentiable there with derivative zero. More generally, if $f$ has derivative $d$ at $x$ and $f(x)=0$ implies $d=0$, then $f_+$ has a derivative at $x$. The bundle defines the interior transversal zero set by
--   $$
--   Z=\{x\in(0,1)\mid f(x)=0\ \text{and}\ f'(x)\ne0\}.
--   $$
--   If $f$ is differentiable at every point of $(0,1)$, then $Z$ is countable.
--
--   The definition locates the zeros excluded by the positive-part differentiability criterion. The countability result supplies a countable exceptional set under interior differentiability of the original profile.
-- source:
--   Chemotaxis/Paper2/IntervalTransversalZeroSet.lean, lines 19-92, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
open Chemotaxis.Paper2 (positivePart)
 theorem positivePart_le_abs_scalar (r : ℝ) :
    positivePart r ≤ |r| := by
  by_cases hr : 0 ≤ r
  · simp [positivePart, hr, abs_of_nonneg hr]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    simp [positivePart, hr', abs_of_nonpos hr']
theorem positivePart_comp_hasDerivAt_zero_of_hasDerivAt_zero
    {f : ℝ → ℝ} {x : ℝ}
    (hf : HasDerivAt f 0 x) (hfx : f x = 0) :
    HasDerivAt (fun y : ℝ => positivePart (f y)) 0 x := by
  rw [hasDerivAt_iff_isLittleO]
  have hf_little :
      (fun y : ℝ => f y) =o[𝓝 x] fun y : ℝ => y - x := by
    simpa [hfx] using hf.isLittleO
  have hpp_bigO :
      (fun y : ℝ => positivePart (f y)) =O[𝓝 x] fun y : ℝ => f y := by
    refine Asymptotics.IsBigO.of_bound' (Filter.Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simpa [abs_of_nonneg (positivePart_nonneg (f y))] using
      positivePart_le_abs_scalar (f y)
  have hpp_little :
      (fun y : ℝ => positivePart (f y)) =o[𝓝 x] fun y : ℝ => y - x :=
    hpp_bigO.trans_isLittleO hf_little
  simpa [hfx, positivePart_eq_zero_of_nonpos (le_refl (0 : ℝ))] using hpp_little
theorem positivePart_comp_hasDerivAt_of_hasDerivAt_not_bad
    {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x)
    (hnot_bad : f x = 0 → f' = 0) :
    ∃ d : ℝ, HasDerivAt (fun y : ℝ => positivePart (f y)) d x := by
  by_cases hpos : 0 < f x
  · have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < f y :=
      hf.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    have hev : (fun y : ℝ => positivePart (f y)) =ᶠ[𝓝 x] f := by
      filter_upwards [hpos_ev] with y hy
      exact positivePart_eq_self_of_nonneg hy.le
    exact ⟨f', hf.congr_of_eventuallyEq hev⟩
  · by_cases hneg : f x < 0
    · have hneg_ev : ∀ᶠ y in 𝓝 x, f y < 0 :=
        hf.continuousAt.tendsto.eventually (isOpen_Iio.mem_nhds hneg)
      have hev : (fun y : ℝ => positivePart (f y)) =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
        filter_upwards [hneg_ev] with y hy
        exact positivePart_eq_zero_of_nonpos hy.le
      exact ⟨0, (hasDerivAt_const (x := x) (c := (0 : ℝ))).congr_of_eventuallyEq hev⟩
    · have hzero : f x = 0 :=
        le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
      have hf0 : HasDerivAt f 0 x := by
        simpa [hnot_bad hzero] using hf
      exact ⟨0, positivePart_comp_hasDerivAt_zero_of_hasDerivAt_zero hf0 hzero⟩
def picardTransversalZeroSet (f : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0 ∧ deriv f x ≠ 0}
theorem picardTransversalZeroSet_countable_of_differentiableAt
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x) :
    (picardTransversalZeroSet f).Countable := by
  let S : Set ℝ := picardTransversalZeroSet f
  have hdisc : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 := hx.1
    have hxderiv : deriv f x ≠ 0 := hx.2.2
    have hev : ∀ᶠ z in 𝓝[≠] x, f z ≠ (0 : ℝ) :=
      (hf x hxIoo).hasDerivAt.eventually_ne hxderiv
    have hcompl : Sᶜ ∈ 𝓝[≠] x := by
      filter_upwards [hev] with z hz
      intro hzS
      exact hz hzS.2.1
    simpa using (Filter.mem_iff_inf_principal_compl.mp hcompl)
  simpa [S] using
    (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hdisc
end Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
end
end


