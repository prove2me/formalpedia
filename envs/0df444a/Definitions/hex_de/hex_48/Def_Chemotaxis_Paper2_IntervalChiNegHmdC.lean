-- Prove2me | Definitions.hex_de.hex_48.Def_Chemotaxis_Paper2_IntervalChiNegHmdC
-- name    : Chemotaxis_Paper2_IntervalChiNegHmdC
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:52.532128+00:00
-- url     : https://prove2.me/theorems/de48f9e4-c2a7-5b21-bacc-75986a21fff9
-- title:
--   Interchange of cosine coefficients and time integration
-- statement:
--   Let $t\ge0$ and let $g$ be jointly measurable on $\mathbb R^2$. Assume either that there is a real constant $C$ with $|g(s,x)|\le C$ for every $s,x$, or that there is a time-dependent function $m$ integrable on $(0,t]$ with respect to Lebesgue measure and satisfying $|g(s,x)|\le m(s)$ for every $s,x$. With cosine coefficients taken on $[0,1]$, each $k\in\mathbb N_0$ satisfies
--
--   $$
--   \widehat{\left(\int_0^t g(s,\cdot)\,ds\right)}_k=\int_0^t\widehat{g(s,\cdot)}_k\,ds.
--   $$
--
--   The identity expresses the cosine coefficient of a time-integrated term as the time integral of its spatial coefficient under either domination hypothesis.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegHmdC.lean, lines 74-200, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegHmdC
open Set MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomain)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.Paper2 (PaperPositiveInitialDatum)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded cosineCoeffs_eq_factor_mul_integral)
theorem cosineCoeffs_integral_swap_ae {t C : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ → ℝ)
    (hmeas : Measurable (Function.uncurry g))
    (hbnd : ∀ s x, |g s x| ≤ C) (k : ℕ) :
    cosineCoeffs (fun x => ∫ s in (0 : ℝ)..t, g s x) k
      = ∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k := by
  set F : ℝ → ℝ → ℝ := fun s x => Real.cos ((k:ℝ) * Real.pi * x) * g s x with hF
  have hcos : Continuous (fun x : ℝ => Real.cos ((k:ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have hFmeas : Measurable (Function.uncurry F) :=
    (hcos.measurable.comp measurable_snd).mul hmeas
  have hFbnd : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ ≤ |C| := by
    intro p
    rw [Real.norm_eq_abs, hF]; simp only [Function.uncurry, abs_mul]
    calc |Real.cos ((k:ℝ) * Real.pi * p.2)| * |g p.1 p.2|
        ≤ 1 * |C| := by
          refine mul_le_mul (Real.abs_cos_le_one _)
            (le_trans (hbnd p.1 p.2) (le_abs_self C)) (abs_nonneg _) (by norm_num)
      _ = |C| := one_mul _
  have hcore : (∫ x in (0 : ℝ)..1,
        Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
      = ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x := by
    have hint_prod : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine ⟨hFmeas.aestronglyMeasurable, ?_⟩
      refine (hasFiniteIntegral_const |C|).mono (Filter.Eventually.of_forall ?_)
      intro p; rw [Real.norm_eq_abs (|C|), abs_abs]; exact hFbnd p
    have hswap := MeasureTheory.integral_integral_swap (f := F) hint_prod
    have hLHS : (∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
        = ∫ x, (∫ s, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) t)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro x _; simp only
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_const_mul]
    have hRHS : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x)
        = ∫ s, (∫ x, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro s _; simp only
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hLHS, hRHS, hswap]
  rw [cosineCoeffs_eq_factor_mul_integral, hcore]
  rw [show (∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k)
      = ∫ s in (0 : ℝ)..t, (if k = 0 then (1:ℝ) else 2)
          * ∫ x in (0 : ℝ)..1, Real.cos ((k:ℝ) * Real.pi * x) * g s x from by
    apply intervalIntegral.integral_congr; intro s _; simp only
    rw [cosineCoeffs_eq_factor_mul_integral]]
  rw [intervalIntegral.integral_const_mul]
theorem cosineCoeffs_integral_swap_ae_L1 {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ → ℝ)
    (hmeas : Measurable (Function.uncurry g)) {μs : ℝ → ℝ}
    (hμs_int : IntegrableOn μs (Set.Ioc (0 : ℝ) t) volume)
    (hbnd : ∀ s x, |g s x| ≤ μs s) (k : ℕ) :
    cosineCoeffs (fun x => ∫ s in (0 : ℝ)..t, g s x) k
      = ∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k := by
  set F : ℝ → ℝ → ℝ := fun s x => Real.cos ((k:ℝ) * Real.pi * x) * g s x with hF
  have hcos : Continuous (fun x : ℝ => Real.cos ((k:ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have hFmeas : Measurable (Function.uncurry F) :=
    (hcos.measurable.comp measurable_snd).mul hmeas
  have hμs_nonneg : ∀ s, 0 ≤ μs s := fun s => le_trans (abs_nonneg (g s 0)) (hbnd s 0)
  have hcore : (∫ x in (0 : ℝ)..1,
        Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
      = ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x := by
    -- integrable majorant `μs(s)·|cos(kπx)|` on the product, via `mul_prod`.
    have hcos_int : IntegrableOn (fun x => |Real.cos ((k:ℝ) * Real.pi * x)|)
        (Set.Ioc (0 : ℝ) 1) volume :=
      (hcos.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hmaj : Integrable (fun p : ℝ × ℝ => μs p.1 * |Real.cos ((k:ℝ) * Real.pi * p.2)|)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
      Integrable.mul_prod hμs_int hcos_int
    have hint_prod : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      refine ⟨hFmeas.aestronglyMeasurable, hmaj.2.mono ?_⟩
      refine Filter.Eventually.of_forall (fun p => ?_)
      rw [Real.norm_eq_abs, hF]; simp only [Function.uncurry, abs_mul]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμs_nonneg p.1), abs_abs]
      calc |Real.cos ((k:ℝ) * Real.pi * p.2)| * |g p.1 p.2|
          ≤ |Real.cos ((k:ℝ) * Real.pi * p.2)| * μs p.1 :=
            mul_le_mul_of_nonneg_left (hbnd p.1 p.2) (abs_nonneg _)
        _ = μs p.1 * |Real.cos ((k:ℝ) * Real.pi * p.2)| := mul_comm _ _
    have hswap := MeasureTheory.integral_integral_swap (f := F) hint_prod
    have hLHS : (∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * (∫ s in (0 : ℝ)..t, g s x))
        = ∫ x, (∫ s, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) t)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro x _; simp only
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_const_mul]
    have hRHS : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          Real.cos ((k:ℝ) * Real.pi * x) * g s x)
        = ∫ s, (∫ x, F s x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
            ∂(volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro s _; simp only
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hLHS, hRHS, hswap]
  rw [cosineCoeffs_eq_factor_mul_integral, hcore]
  rw [show (∫ s in (0 : ℝ)..t, cosineCoeffs (g s) k)
      = ∫ s in (0 : ℝ)..t, (if k = 0 then (1:ℝ) else 2)
          * ∫ x in (0 : ℝ)..1, Real.cos ((k:ℝ) * Real.pi * x) * g s x from by
    apply intervalIntegral.integral_congr; intro s _; simp only
    rw [cosineCoeffs_eq_factor_mul_integral]]
  rw [intervalIntegral.integral_const_mul]
end Chemotaxis.Paper2.IntervalChiNegHmdC
end
end


