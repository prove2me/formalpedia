-- Prove2me | Definitions.hex_cd.hex_46.Def_Chemotaxis_Paper2_IntervalChiNegH1ChemDivRepresentative
-- name    : Chemotaxis_Paper2_IntervalChiNegH1ChemDivRepresentative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:05.10333+00:00
-- url     : https://prove2.me/theorems/cd46fa83-70c6-5ce9-a403-56fddf04e4b7
-- title:
--   Physical representation of the interval chemotaxis divergence
-- statement:
--   For the real-line extensions of the interval fields $u$ and $v$, define the physical divergence representative by the product rule with $v_{xx}$ replaced by $\mu v-\nu u^\gamma$.
--
--   $$
--   D=\frac{u_xv_x}{(1+v)^\beta}+\frac{u(\mu v-\nu u^\gamma)}{(1+v)^\beta}-\frac{\beta u(v_x)^2}{(1+v)^{\beta+1}}.
--   $$
--
--   On $[0,1]$, the extension of the literal interval divergence agrees with the interval point formula. For a classical solution up to time $T$, both this extended divergence and the representative obtained from the elliptic resolvent agree with $D$ at every $0<t<T$ and $0<x<1$. The representative $D$ is jointly continuous on $[a,b]\times[0,1]$ whenever $0<a\le b<T$.
--
--   The representative gives a continuous closed-slab version of the divergence for the $H^1$ analysis without asserting equality with the literal extended divergence at the spatial endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegH1ChemDivRepresentative.lean, lines 29-303, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_23.hex_dc.Def_Chemotaxis_PDE_Interval_IntervalCoupledClassicalBallEstimates
import Definitions.hex_27.hex_4b.Def_Chemotaxis_PDE_Interval_MoserDxJointContinuity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped BigOperators Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalCoupledClassicalBallEstimates
open Chemotaxis.IntervalResolverLaplacianTransfer
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegH1ChemDivRepresentative
/-- Physical product-rule representative for
`∂ₓ (u * v_x / (1+v)^β)`, with `v_xx` replaced by the elliptic reaction
representative `μ v - ν u^γ`.

This is intended for closed spatial slabs as a continuous representative.  It
is not a claim about endpoint equality with the literal lifted
`intervalDomain.chemotaxisDiv`. -/
abbrev liftChemotaxisDivPhysicalRep (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  deriv (intervalDomainLift (u t)) x *
      deriv (intervalDomainLift (v t)) x /
    (1 + intervalDomainLift (v t) x) ^ p.β +
  intervalDomainLift (u t) x *
      (p.μ * intervalDomainLift (v t) x -
        p.ν * (intervalDomainLift (u t) x) ^ p.γ) /
    (1 + intervalDomainLift (v t) x) ^ p.β -
  p.β * intervalDomainLift (u t) x *
      (deriv (intervalDomainLift (v t)) x) ^ 2 /
    (1 + intervalDomainLift (v t) x) ^ (p.β + 1)
/-- On the open spatial interior, the resolver-based chemotaxis-divergence
representative from the classical ball estimates is the physical product-rule
representative used by the H¹ route. -/
theorem intervalChemDivRepr_eq_liftChemotaxisDivPhysicalRep_interior
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T t x : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalChemDivRepr p (u t) (v t) ⟨x, Set.Ioo_subset_Icc_self hx⟩ =
      liftChemotaxisDivPhysicalRep p u v t x := by
  classical
  let X : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
  have hgrad :
      deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x :=
    solution_lift_v_deriv_eq_resolverGrad hsol ht hx
  have hdecay : SourceCoeffQuadraticDecay p (u t) :=
    sourceCoeffQuadraticDecay_of_solution hsol ht
  have hR :
      intervalNeumannResolverR p (u t) X =
        intervalDomainLift (v t) x := by
    simpa [X] using
      solution_v_eq_resolver_pointwise_of_solution_interior hsol ht hx
  have hsource :
      intervalNeumannResolverSourceValue p (u t) X =
        p.ν * (intervalDomainLift (u t) x) ^ p.γ := by
    simpa [X] using
      sourceValue_eq_source (p := p) (T := T) (u := u) (v := v)
        hsol ht X
  have hrlap :
      intervalNeumannResolverRLap p (u t) X =
        p.μ * intervalDomainLift (v t) x -
          p.ν * (intervalDomainLift (u t) x) ^ p.γ := by
    rw [intervalNeumannResolverRLap_elliptic_identity hdecay X, hR, hsource]
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x :=
    solution_lift_v_nonneg_Icc hsol ht x hxIcc
  have hbase_pos : 0 < 1 + intervalDomainLift (v t) x := by
    linarith
  have hneg_beta :
      (1 + intervalDomainLift (v t) x) ^ (-p.β) =
        ((1 + intervalDomainLift (v t) x) ^ p.β)⁻¹ :=
    Real.rpow_neg hbase_pos.le p.β
  have hneg_beta_one :
      (1 + intervalDomainLift (v t) x) ^ (-p.β - 1) =
        ((1 + intervalDomainLift (v t) x) ^ (p.β + 1))⁻¹ := by
    have h := Real.rpow_neg hbase_pos.le (p.β + 1)
    have hexp : -(p.β + 1) = -p.β - 1 := by ring
    rwa [hexp] at h
  change intervalChemDivRepr p (u t) (v t) X =
    liftChemotaxisDivPhysicalRep p u v t x
  unfold intervalChemDivRepr liftChemotaxisDivPhysicalRep
  rw [← hgrad, hrlap, hneg_beta, hneg_beta_one]
  simp only [X, div_eq_mul_inv]
/-- The literal lifted interval-domain chemotaxis divergence is the interval
point formula on the interval branch. -/
theorem lift_chemotaxisDiv_eq_intervalDomainChemotaxisDiv
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift
        (fun X : intervalDomainPoint =>
          intervalDomain.chemotaxisDiv p u v X) x =
      intervalDomainChemotaxisDiv p u v ⟨x, hx⟩ := by
  simp [intervalDomain, intervalDomainLift, hx]
/-- Interior pointwise equality between the literal lifted chemotaxis-divergence
term and the physical representative. -/
theorem lift_chemotaxisDiv_eq_liftChemotaxisDivPhysicalRep_interior
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T t x : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift
        (fun X : intervalDomainPoint =>
          intervalDomain.chemotaxisDiv p (u t) (v t) X) x =
      liftChemotaxisDivPhysicalRep p u v t x := by
  let X : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
  calc
    intervalDomainLift
        (fun X : intervalDomainPoint =>
          intervalDomain.chemotaxisDiv p (u t) (v t) X) x
        = intervalDomainChemotaxisDiv p (u t) (v t) X := by
          simpa [X] using
            lift_chemotaxisDiv_eq_intervalDomainChemotaxisDiv
              (p := p) (u := u t) (v := v t)
              (x := x) (Set.Ioo_subset_Icc_self hx)
    _ = intervalChemDivRepr p (u t) (v t) X := by
          exact intervalDomainChemotaxisDiv_eq_chemDivRepr_interior
            (p := p) (T := T) (u := u) (v := v) hsol ht hx
    _ = liftChemotaxisDivPhysicalRep p u v t x := by
          exact intervalChemDivRepr_eq_liftChemotaxisDivPhysicalRep_interior
            (p := p) (T := T) (u := u) (v := v) hsol ht hx
/-- Classical solutions supply closed-spatial strict-slab continuity of the
physical chemotaxis-divergence representative. -/
theorem liftChemotaxisDivPhysicalRep_continuousOn_strictSlab_of_classicalSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T a b : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (_hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (Function.uncurry (liftChemotaxisDivPhysicalRep p u v))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    refine Set.prod_mono ?_ (Subset.rfl)
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  have hu_all :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.2.1
  have hv_all :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.2.2
  have hu :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu_all.mono hsub
  have hv :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hv_all.mono hsub
  have hux :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => deriv (intervalDomainLift (u t)) x))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    (intervalDomain_dx_u_jointlyContinuous (params := p)
      (T := T) (u := u) (v := v) hsol).mono hsub
  have hvx :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => deriv (intervalDomainLift (v t)) x))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    (intervalDomain_dx_v_jointlyContinuous (params := p)
      (T := T) (u := u) (v := v) hsol).mono hsub
  have hvxxRep :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            p.μ * intervalDomainLift (v t) x -
              p.ν * (intervalDomainLift (u t) x) ^ p.γ))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    (intervalDomain_v_xx_reaction_jointContinuous (params := p)
      (T := T) (u := u) (v := v) hsol).mono hsub
  have hbase :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          1 +
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add hv
  have hbase_pos :
      ∀ z ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1,
        0 <
          1 +
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z := by
    intro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    simp only [Function.uncurry_apply_pair]
    rw [intervalDomainLift, dif_pos hx]
    have hv_nonneg : 0 ≤ v t ⟨x, hx⟩ :=
      hsol.v_nonneg (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hbT)
    linarith
  have hden_beta :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (1 +
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^ p.β)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hbase.rpow_const
      (fun z hz => Or.inl (ne_of_gt (hbase_pos z hz)))
  have hden_beta_ne :
      ∀ z ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1,
        (1 +
          Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^
            p.β ≠ 0 := by
    intro z hz
    exact ne_of_gt (Real.rpow_pos_of_pos (hbase_pos z hz) _)
  have hden_beta_one :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (1 +
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^
            (p.β + 1))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hbase.rpow_const
      (fun z hz => Or.inl (ne_of_gt (hbase_pos z hz)))
  have hden_beta_one_ne :
      ∀ z ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1,
        (1 +
          Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^
            (p.β + 1) ≠ 0 := by
    intro z hz
    exact ne_of_gt (Real.rpow_pos_of_pos (hbase_pos z hz) _)
  have hterm1 :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          Function.uncurry
              (fun (t : ℝ) (x : ℝ) => deriv (intervalDomainLift (u t)) x) z *
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => deriv (intervalDomainLift (v t)) x) z /
            (1 +
              Function.uncurry
                (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^ p.β)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hux.mul hvx).div hden_beta hden_beta_ne
  have hterm2 :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z *
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) =>
                p.μ * intervalDomainLift (v t) x -
                  p.ν * (intervalDomainLift (u t) x) ^ p.γ) z /
            (1 +
              Function.uncurry
                (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^ p.β)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hu.mul hvxxRep).div hden_beta hden_beta_ne
  have hterm3 :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (p.β *
              Function.uncurry
                (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z) *
            (Function.uncurry
              (fun (t : ℝ) (x : ℝ) =>
                deriv (intervalDomainLift (v t)) x) z) ^ 2 /
            (1 +
              Function.uncurry
                (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^
              (p.β + 1))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((hu.const_mul p.β).mul (hvx.pow 2)).div hden_beta_one hden_beta_one_ne
  have hsimpa := (hterm1.add hterm2).sub hterm3
  simp only [Function.uncurry, Icc_prod_Icc] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper2.IntervalChiNegH1ChemDivRepresentative
end
end


