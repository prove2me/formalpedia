-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.solution_v_rawCoeff_ellipticM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:34.598885+00:00
-- url     : https://prove2.me/submissions/7b602fc6-45c3-4235-8945-3b9f3698a778

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)

theorem solution
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
        (∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) *
          intervalDomainLift (v t) x) =
      ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) *
        (p.ν * intervalDomainLift (u t) x ^ p.γ) := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have h7 := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨hC2, hbc0, hbc1⟩ := h7
  have h6 := (hreg.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := h6
  set V : ℝ → ℝ := intervalDomainLift (v t) with hV
  have hIBP := intervalCosineLaplacianCoeff_eq_of_contDiffOn
    k hC2 htend0 htend1 hbc0 hbc1
  have hpde : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 →
      deriv (deriv V) x = p.μ * V x - p.ν * intervalDomainLift (u t) x ^ p.γ := by
    intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    set xp : intervalDomainPoint := ⟨x, hxIcc⟩ with hxp
    have hxIn : xp ∈ intervalDomainM.inside := hx
    have hpv := hsol.pde_v ht.1 ht.2 hxIn
    have hlap : intervalDomainM.laplacian (v t) xp = deriv (deriv V) x := by
      change intervalDomainLaplacian (v t) xp = deriv (deriv V) x
      simp only [intervalDomainLaplacian, hV, hxp]
    have hvval : v t xp = V x := by
      simp only [hV, intervalDomainLift, hxIcc, dif_pos, hxp]
    have huval : (u t xp) ^ p.γ = intervalDomainLift (u t) x ^ p.γ := by
      simp only [intervalDomainLift, hxIcc, dif_pos, hxp]
    rw [hlap, hvval, huval] at hpv
    linarith [hpv]
  have hint_eq :
      (∫ x in (0 : ℝ)..1,
          Real.cos ((k : ℝ) * Real.pi * x) * deriv (deriv V) x) =
        ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) *
          (p.μ * V x - p.ν * intervalDomainLift (u t) x ^ p.γ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
    refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨hxIoc, hne⟩ := hx
    simp only [Set.mem_singleton_iff]
    by_contra hx1
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
    exact hne (by rw [hpde x hxIoo])
  rw [hint_eq] at hIBP
  have hsplit :
      (∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) *
          (p.μ * V x - p.ν * intervalDomainLift (u t) x ^ p.γ)) =
        p.μ * (∫ x in (0 : ℝ)..1,
          Real.cos ((k : ℝ) * Real.pi * x) * V x) -
          (∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) *
            (p.ν * intervalDomainLift (u t) x ^ p.γ)) := by
    have hVcont : ContinuousOn V (Set.uIcc (0 : ℝ) 1) :=
      continuousOn_of_contDiffOn_two hC2
    have hUcont : ContinuousOn (intervalDomainLift (u t))
        (Set.uIcc (0 : ℝ) 1) := by
      have hC2u := (hreg.2.2.2.2.1 t ht).1.1
      exact continuousOn_of_contDiffOn_two hC2u
    have hcos_cont : ContinuousOn
        (fun x : ℝ => Real.cos ((k : ℝ) * Real.pi * x))
        (Set.uIcc (0 : ℝ) 1) :=
      (Real.continuous_cos.comp (by fun_prop)).continuousOn
    have hUpow : ContinuousOn
        (fun x : ℝ => intervalDomainLift (u t) x ^ p.γ)
        (Set.uIcc (0 : ℝ) 1) :=
      hUcont.rpow_const (fun _ _ => Or.inr p.hγ.le)
    have hII1 : IntervalIntegrable
        (fun x => p.μ * (Real.cos ((k : ℝ) * Real.pi * x) * V x))
        volume 0 1 := by
      exact (continuousOn_const.mul (hcos_cont.mul hVcont)).intervalIntegrable
    have hII2 : IntervalIntegrable
        (fun x => Real.cos ((k : ℝ) * Real.pi * x) *
          (p.ν * intervalDomainLift (u t) x ^ p.γ)) volume 0 1 := by
      exact (hcos_cont.mul (continuousOn_const.mul hUpow)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hII1 hII2]
    refine intervalIntegral.integral_congr ?_
    intro x _
    ring
  rw [hsplit] at hIBP
  have hexpand : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * V x) =
        p.μ * (∫ x in (0 : ℝ)..1,
          Real.cos ((k : ℝ) * Real.pi * x) * V x) +
        ((k : ℝ) * Real.pi) ^ 2 *
          (∫ x in (0 : ℝ)..1,
            Real.cos ((k : ℝ) * Real.pi * x) * V x) := by ring
  rw [hexpand]
  linarith [hIBP]
