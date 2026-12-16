-- Prove2me | Definitions.hex_82.hex_53.Def_Chemotaxis_Paper2_IntervalChiNegH1LiftDeriv2Transfer
-- name    : Chemotaxis_Paper2_IntervalChiNegH1LiftDeriv2Transfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:08.966893+00:00
-- url     : https://prove2.me/theorems/82538302-cb1a-5e9e-8044-52f66e0b6631
-- title:
--   Equation-based representatives of the second spatial derivative
-- statement:
--   Two representatives are defined by rearranging the density equation, with $D$ taken either as the literal extended chemotaxis divergence or as a specified representative of that divergence.
--
--   $$
--   F_D=u_t+\chi_0D-u(a-bu^\alpha).
--   $$
--
--   The auxiliary continuity statement applies on any subset of the time-space plane on which the time derivative, the specified divergence representative, and the logistic reaction are continuous. A classical solution up to time $T$ supplies continuity of the time derivative and the logistic reaction on $[s_0,s_1]\times[0,1]$ for $0<s_0\le s_1<T$. With the literal divergence, $F_D=u_{xx}$ for $0<t<T$ and $0<x<1$.
--
--   The formulation permits the use of a continuous closed-slab right-hand side in spatial $L^1$ arguments when the substituted divergence agrees with the literal one on the open interval.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegH1LiftDeriv2Transfer.lean, lines 44-185, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_27.hex_4b.Def_Chemotaxis_PDE_Interval_MoserDxJointContinuity
import Definitions.hex_8c.hex_f5.Def_Chemotaxis_Paper2_IntervalChiNegH1EnergyIdentity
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
open Chemotaxis.PDE
open MeasureTheory Set
open scoped BigOperators Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
/-- Physical strict-slab representative for the `u`-equation solved as
`u_xx = u_t + chi * chemotaxisDiv - reaction`. -/
abbrev liftDeriv2PhysicalRHS (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  liftTimeDeriv u t x +
    p.χ₀ *
      intervalDomainLift
        (fun X : intervalDomainPoint =>
          intervalDomain.chemotaxisDiv p (u t) (v t) X) x -
    intervalDomainLift (u t) x *
      (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α)
/-- Physical strict-slab representative with the chemotaxis-divergence term
replaced by a closed-slab continuous representative.  The actual chemotaxis
lift only needs to agree with `chemRep` on the spatial interior for the L¹
route below. -/
abbrev liftDeriv2PhysicalRHSWithChemRep (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (chemRep : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  liftTimeDeriv u t x + p.χ₀ * chemRep t x -
    intervalDomainLift (u t) x *
      (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α)
/-- The chem-representative RHS is continuous wherever its time derivative,
chem representative, and reaction components are continuous. -/
theorem liftDeriv2PhysicalRHSWithChemRep_continuousOn_of_components
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    {chemRep : ℝ → ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hTime :
      ContinuousOn (Function.uncurry (fun t x => liftTimeDeriv u t x)) s)
    (hChemRep :
      ContinuousOn (Function.uncurry chemRep) s)
    (hReact :
      ContinuousOn
        (Function.uncurry
          (fun t x =>
            intervalDomainLift (u t) x *
              (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α))) s) :
    ContinuousOn
      (Function.uncurry (liftDeriv2PhysicalRHSWithChemRep p u chemRep)) s := by
  have hsimpa := (hTime.add (hChemRep.const_mul p.χ₀)).sub hReact
  simp only [Function.uncurry] at hsimpa ⊢; exact hsimpa
/-- A classical solution supplies strict-slab continuity of `liftTimeDeriv`. -/
theorem liftTimeDeriv_continuousOn_strictSlab_of_classicalSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T a b : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (_hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (Function.uncurry (fun t x => liftTimeDeriv u t x))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hTime :
      ContinuousOn (Function.uncurry (fun t x => liftTimeDeriv u t x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.1.1
  refine hTime.mono (Set.prod_mono ?_ (Subset.rfl))
  intro t ht
  exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
/-- A classical solution supplies strict-slab continuity of the logistic
reaction component in the physical `u_xx` representative. -/
theorem logisticReaction_continuousOn_strictSlab_of_classicalSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T a b : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (_hab : a ≤ b) (hbT : b < T) :
    ContinuousOn
      (Function.uncurry
        (fun t x =>
          intervalDomainLift (u t) x *
            (p.a - p.b * (intervalDomainLift (u t) x) ^ p.α)))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu_all :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.2.1
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    refine Set.prod_mono ?_ (Subset.rfl)
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hu :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu_all.mono hsub
  have hu_pos :
      ∀ z ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1,
        0 <
          Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z := by
    intro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    simp only [Function.uncurry_apply_pair]
    rw [intervalDomainLift, dif_pos hx]
    exact hsol.u_pos_prime (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hbT)
  have hupow :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z) ^ p.α)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
    exact hu.rpow_const (fun z hz => Or.inl (ne_of_gt (hu_pos z hz)))
  have hsimpa := hu.mul
    ((continuousOn_const (c := p.a)).sub (hupow.const_mul p.b))
  refine hsimpa.congr (fun z _ => ?_)
  simp [Function.uncurry]
/-- On the open spatial interior, the classical `u`-equation identifies the
lifted second derivative with the physical RHS. -/
theorem liftDeriv2_eq_liftDeriv2PhysicalRHS_interior_of_classicalSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {T t x : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    liftDeriv2 u t x = liftDeriv2PhysicalRHS p u v t x := by
  let X : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
  have hXin : X ∈ intervalDomain.inside := by
    change (X.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    exact hx
  have hpde :
      intervalDomain.laplacian (u t) X =
        intervalDomain.timeDeriv u t X
          + p.χ₀ * intervalDomain.chemotaxisDiv p (u t) (v t) X
          - u t X * (p.a - p.b * (u t X) ^ p.α) :=
    intervalDomain_laplacian_u_eq_time_chem_logistic
      (params := p) (T := T) (u := u) (v := v)
      hsol ht.1 ht.2 hXin
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  simpa [liftDeriv2, liftTimeDeriv, liftDeriv2PhysicalRHS,
    intervalDomain, intervalDomainLaplacian, intervalDomainLift, hxIcc, X]
    using hpde
end Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
end
end


