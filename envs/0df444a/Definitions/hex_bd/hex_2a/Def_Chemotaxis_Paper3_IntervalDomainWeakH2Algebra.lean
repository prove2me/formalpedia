-- Prove2me | Definitions.hex_bd.hex_2a.Def_Chemotaxis_Paper3_IntervalDomainWeakH2Algebra
-- name    : Chemotaxis_Paper3_IntervalDomainWeakH2Algebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:39:55.130177+00:00
-- url     : https://prove2.me/theorems/bd2a23f0-6804-5ffd-b723-cbf34bb79676
-- title:
--   Weak Neumann regularity under constants and subtraction
-- statement:
--   On $[0,1]$, the weak $H^2$ Neumann condition encodes a weak second derivative through integration by parts with homogeneous Neumann boundary conditions. Every real constant has this regularity. If $f$ and $g$ each have it and both are integrable on $[0,1]$, then their difference has the same regularity with weak second derivative
--   $$
--   (f-g)''=f''-g''.
--   $$
--   A weak Neumann profile that is also continuous on $[0,1]$ supplies qualitative regularity for the Neumann elliptic resolvent, including summability of its cosine coefficients from quadratic decay. Continuity here is on the closed interval and does not require differentiability of the extension constant beyond either endpoint.
--
--   These constructions preserve the weak Neumann condition when a constant equilibrium is subtracted and provide admissible continuous source profiles for the elliptic resolvent.
-- source:
--   Chemotaxis/Paper3/IntervalDomainWeakH2Algebra.lean, lines 16-104, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5f.hex_92.Def_Chemotaxis_Paper2_IntervalReflCircleContinuousOn
import Definitions.hex_62.hex_92.Def_Chemotaxis_Paper3_IntervalDomainSignalC2Transfer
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.Paper2
noncomputable section
noncomputable def intervalWeakH2Neumann_const (c : ℝ) :
    IntervalWeakH2Neumann (fun _x : ℝ => c) :=
  intervalWeakH2Neumann_of_contDiffOn
    (by fun_prop) (by simp) (by simp) (by simp) (by simp)
/-- Weak Neumann `H²` is stable under subtraction when the two original
profiles are interval-integrable. -/
noncomputable def IntervalWeakH2Neumann.sub
    {f g : ℝ → ℝ} (Hf : IntervalWeakH2Neumann f)
    (Hg : IntervalWeakH2Neumann g)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    IntervalWeakH2Neumann (fun x => f x - g x) where
  secondDeriv := fun x => Hf.secondDeriv x - Hg.secondDeriv x
  second_intervalIntegrable :=
    Hf.second_intervalIntegrable.sub Hg.second_intervalIntegrable
  second_abs_integral_bound := by
    let B := ∫ x in (0 : ℝ)..1,
      |Hf.secondDeriv x - Hg.secondDeriv x|
    refine ⟨B, ?_, le_rfl⟩
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ => abs_nonneg _)
  weak_cosine_laplacian := by
    intro k
    let c : ℝ → ℝ := fun x => Real.cos ((k : ℝ) * Real.pi * x)
    have hc : ContinuousOn c (Set.uIcc (0 : ℝ) 1) := by fun_prop
    have hf2 := Hf.second_intervalIntegrable.continuousOn_mul hc
    have hg2 := Hg.second_intervalIntegrable.continuousOn_mul hc
    have hfc := hf.continuousOn_mul hc
    have hgc := hg.continuousOn_mul hc
    change (∫ x in (0 : ℝ)..1,
        c x * (Hf.secondDeriv x - Hg.secondDeriv x)) =
      -((k : ℝ) * Real.pi) ^ 2 *
        ∫ x in (0 : ℝ)..1, c x * (f x - g x)
    rw [show (∫ x in (0 : ℝ)..1,
        c x * (Hf.secondDeriv x - Hg.secondDeriv x)) =
      (∫ x in (0 : ℝ)..1, c x * Hf.secondDeriv x) -
        ∫ x in (0 : ℝ)..1, c x * Hg.secondDeriv x by
          rw [← intervalIntegral.integral_sub hf2 hg2]
          apply intervalIntegral.integral_congr
          intro x _
          ring,
      show (∫ x in (0 : ℝ)..1, c x * (f x - g x)) =
        (∫ x in (0 : ℝ)..1, c x * f x) -
          ∫ x in (0 : ℝ)..1, c x * g x by
            rw [← intervalIntegral.integral_sub hfc hgc]
            apply intervalIntegral.integral_congr
            intro x _
            ring,
      Hf.weak_cosine_laplacian k, Hg.weak_cosine_laplacian k]
    ring
/-- A weak certificate plus closed-interval continuity produces the complete
qualitative resolver package.  Fourier summability is recovered from the
certificate's quadratic cosine decay, so no endpoint regularity is hidden in
the clamped global representative. -/
noncomputable def resolvedSourceProfileRegularity_of_weakH2
    {f : ℝ → ℝ} (H : IntervalWeakH2Neumann f)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ResolvedSourceProfileRegularity f := by
  let F : ℝ → ℝ := fun x => f (clamp01 x)
  have hFcont : Continuous F := by
    refine continuousOn_univ.mp ?_
    exact hcont.comp clamp01_continuous.continuousOn
      (fun x _ => clamp01_mem x)
  have hFeq : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = f x := by
    intro x hx
    dsimp [F]
    rw [clamp01_eq_self hx]
  let hex := intervalWeakH2Neumann_cosineCoeff_quadratic_decay H
  let C := Classical.choose hex
  have hC := (Classical.choose_spec hex).1
  have hdecay := (Classical.choose_spec hex).2
  let Hd : ResolvedSourceCoeffQuadraticDecay (cosineCoeffs f) :=
    ⟨C, hC, hdecay⟩
  have hfabs : Summable (fun n : ℕ => |cosineCoeffs f n|) := Hd.abs_summable
  have hFabs : Summable (fun n : ℕ => |cosineCoeffs F n|) := by
    refine hfabs.congr (fun n => ?_)
    rw [cosineCoeffs_congr_on_Icc (fun x hx => hFeq x hx) n]
  have hFsum :=
    IntervalReflCircleContinuousOn.fourierCoeff_reflCircle_summable_of_cosineCoeff_abs_continuousOn
      hFcont.continuousOn hFabs
  exact
    { weakH2 := H
      representative := F
      representative_continuous := hFcont
      representative_fourier_summable := hFsum
      representative_eq := hFeq
      coeff_eq := fun k =>
        cosineCoeffs_congr_on_Icc (fun x hx => (hFeq x hx).symm) k }
end
end Chemotaxis.Paper3
end


