-- Prove2me | Definitions.hex_1f.hex_4c.Def_Chemotaxis_Paper2_IntervalDomainPositiveWindowK1OnEndpoint
-- name    : Chemotaxis_Paper2_IntervalDomainPositiveWindowK1OnEndpoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:59.732711+00:00
-- url     : https://prove2.me/theorems/1f4c3482-51b8-546c-ad49-0b3142d3b896
-- title:
--   Continuity of cosine coefficients on a closed time window
-- statement:
--   Let $f$ be jointly continuous on $[c,T]\times[0,1]$. For each fixed $k\in\mathbb N$, its spatial cosine coefficient varies continuously with the time parameter,
--   $$
--   \sigma\longmapsto\widehat{f(\sigma,\cdot)}_k,\qquad \sigma\in[c,T].
--   $$
--
--   This auxiliary fact transfers joint continuity of the source to continuity of each spatial mode on the full closed time window, including its endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalDomainPositiveWindowK1OnEndpoint.lean, lines 28-120, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalMildPicardRegularity (logisticSourceFun logisticLifted_eq_logisticSourceFun_on_Icc
  cosineCoeffs_eq_factor_mul_integral cosineCoeffs_abs_le_of_continuous_bounded)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
noncomputable section
namespace Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint
/-- A compact-parameter dominated-convergence lemma for cosine coefficients. -/
theorem cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
    {f : ℝ → ℝ → ℝ} {c T : ℝ} (k : ℕ)
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc c T ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun σ => cosineCoeffs (f σ) k) (Set.Icc c T) := by
  classical
  set I : Set ℝ := Set.Icc c T with hIdef
  set K : Set (ℝ × ℝ) := I ×ˢ Set.Icc (0 : ℝ) 1 with hKdef
  set F : ℝ → ℝ → ℝ :=
    fun σ x => Real.cos ((k : ℝ) * Real.pi * x) * f σ x with hFdef
  have hfK : ContinuousOn (Function.uncurry f) K := by
    simpa [hIdef, hKdef] using hf
  have hcos_cont :
      Continuous (fun x : ℝ => Real.cos ((k : ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have hFcont : ContinuousOn (Function.uncurry F) K := by
    rw [hFdef]
    exact (hcos_cont.comp continuous_snd).continuousOn.mul hfK
  have hKcompact : IsCompact K := by
    rw [hKdef, hIdef]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hFcont.norm
  set B' := max B 0 with hB'def
  have hB'nn : 0 ≤ B' := le_max_right _ _
  have hFbd : ∀ σ ∈ I, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖F σ x‖ ≤ B' := by
    intro σ hσ x hx
    have hmem : (σ, x) ∈ K := by
      rw [hKdef]
      exact Set.mem_prod.mpr ⟨hσ, hx⟩
    have : ‖Function.uncurry F (σ, x)‖ ≤ B :=
      hB (Set.mem_image_of_mem _ hmem)
    have hBle : B ≤ B' := by
      rw [hB'def]
      exact le_max_left _ _
    have hle : ‖Function.uncurry F (σ, x)‖ ≤ B' := le_trans this hBle
    simpa [Function.uncurry] using hle
  have hsec_cont :
      ∀ σ ∈ I, ContinuousOn (F σ) (Set.Icc (0 : ℝ) 1) := by
    intro σ hσ
    have hmaps : Set.MapsTo (fun x : ℝ => ((σ, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) K := by
      intro x hx
      rw [hKdef]
      exact Set.mem_prod.mpr ⟨hσ, hx⟩
    have hpair_cont : ContinuousOn (fun x : ℝ => ((σ, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp : ContinuousOn
        ((Function.uncurry F) ∘ fun x : ℝ => ((σ, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      hFcont.comp hpair_cont hmaps
    simpa [Function.comp_def, Function.uncurry] using hcomp
  intro σ₀ hσ₀
  have hint_cont :
      ContinuousWithinAt (fun σ => ∫ x in (0 : ℝ)..1, F σ x) I σ₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ => B') ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hcont : ContinuousOn (F σ) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hsec_cont σ hσ
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact hFbd σ hσ x ⟨hx.1.le, hx.2⟩
    · refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have hcwa : ContinuousWithinAt (fun σ => F σ x) I σ₀ := by
        have hmaps : Set.MapsTo (fun σ : ℝ => ((σ, x) : ℝ × ℝ)) I K := by
          intro σ hσ
          rw [hKdef]
          exact Set.mem_prod.mpr ⟨hσ, hxIcc⟩
        have hpair_cont : ContinuousOn (fun σ : ℝ => ((σ, x) : ℝ × ℝ)) I :=
          continuousOn_id.prodMk continuousOn_const
        have hcomp : ContinuousOn
            ((Function.uncurry F) ∘ fun σ : ℝ => ((σ, x) : ℝ × ℝ)) I :=
          hFcont.comp hpair_cont hmaps
        simpa [Function.comp_def, Function.uncurry] using
          hcomp.continuousWithinAt hσ₀
      exact hcwa
  have hadeq : ∀ σ, cosineCoeffs (f σ) k =
      (if k = 0 then (1 : ℝ) else 2) * ∫ x in (0 : ℝ)..1, F σ x := by
    intro σ
    rw [hFdef, cosineCoeffs_eq_factor_mul_integral]
  have hfun : (fun σ => cosineCoeffs (f σ) k) =
      fun σ => (if k = 0 then (1 : ℝ) else 2) *
        ∫ x in (0 : ℝ)..1, F σ x := funext hadeq
  rw [hfun]
  exact hint_cont.const_mul _
end Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint
end
end


