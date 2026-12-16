-- Prove2me | Definitions.hex_2d.hex_74.Def_Chemotaxis_Paper3_IntervalDomainFluxDerivativeIntegrability
-- name    : Chemotaxis_Paper3_IntervalDomainFluxDerivativeIntegrability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:00:23.303032+00:00
-- url     : https://prove2.me/theorems/2d74d6f5-7519-54f2-b195-f25e7271a5e9
-- title:
--   Interval integrability of the physical flux remainder derivative
-- statement:
--   For a classical solution on the unit interval, the flux remainder result uses square integrability of the linear signal Laplacian to obtain interval integrability of the spatial derivative of the exact physical flux remainder. A separate auxiliary fact states that agreement throughout $(0,1)$ with an interval-integrable function suffices for interval integrability from $0$ to $1$.
--
--   $$
--   \partial_x R_{\mathrm{flux}}(t,\cdot)\in L^1((0,1)).
--   $$
--
--   This supplies the integrability premise for identifying the modal contribution of the flux remainder through its spatial derivative without prescribing derivative values at the endpoints.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFluxDerivativeIntegrability.lean, lines 13-86, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b9.hex_d5.Def_Chemotaxis_Paper3_IntervalDomainChemotaxisRemainderMode
import Definitions.hex_e0.hex_12.Def_Chemotaxis_Paper3_IntervalDomainL2ProductBounds
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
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
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalIntegrable_congr_Ioo
    {f g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) :
    IntervalIntegrable f volume 0 1 := by
  refine hg.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) 1) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [hrestrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (heq x hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Once the linear signal laplacian is in `L²`, the exact physical flux
remainder has an interval-integrable derivative.  This closes the qualitative
integrability premise used by the modal route-(a) identification. -/
theorem paper3ChemFluxRemainder_deriv_intervalIntegrable
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hm : p.m = 1)
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (hz1xx : MemLp (paper3LinearSignalLaplacian p uStar (u t)) 2
      (intervalMeasure 1)) :
    IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1 := by
  let z1xx : ℝ → ℝ := paper3LinearSignalLaplacian p uStar (u t)
  let c : ℝ := uStar * paper3SensitivityFactor p.β vStar
  let linFlux : ℝ → ℝ := paper3LinearChemFluxProfile p uStar vStar (u t)
  let fullFlux : ℝ → ℝ :=
    Chemotaxis.Paper2.IntervalDomainM.intervalFluxM p (u t) (v t)
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  have hfullInt : IntervalIntegrable (deriv fullFlux) volume 0 1 := by
    simpa [fullFlux] using
      Chemotaxis.Paper2.IntervalDomainM.deriv_fluxM_intervalIntegrable
        hsolM ht.1 ht.2
  have hz1Int : IntervalIntegrable z1xx volume 0 1 := by
    simpa [z1xx] using
      Chemotaxis.Paper3.MemLp.intervalIntegrable_two_unit hz1xx
  have hlinModelInt : IntervalIntegrable (fun x => c * z1xx x) volume 0 1 :=
    hz1Int.const_mul c
  have hlinHas : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt linFlux (c * z1xx x) x := by
    intro x hx
    have hz := paper3LinearSignalGradient_hasDerivAt_laplacian
      p uStar (u t) Hlin hx
    have hscaled := hz.const_mul c
    change HasDerivAt
      (fun y => uStar ^ p.m * paper3SensitivityFactor p.β vStar *
        paper3LinearSignalGradient p uStar (u t) y)
      (c * z1xx x) x
    rw [hm, Real.rpow_one]
    simpa [c, z1xx] using hscaled
  have hlinInt : IntervalIntegrable (deriv linFlux) volume 0 1 :=
    intervalIntegrable_congr_Ioo hlinModelInt
      (fun x hx => (hlinHas x hx).deriv)
  have hmodelInt : IntervalIntegrable
      (fun x => deriv fullFlux x - deriv linFlux x) volume 0 1 :=
    hfullInt.sub hlinInt
  apply intervalIntegrable_congr_Ioo hmodelInt
  intro x hx
  have hfullDiff : DifferentiableAt ℝ fullFlux x := by
    have hC1 := Chemotaxis.Paper2.IntervalDomainM.fluxM_contDiffOn_Icc
      hsolM ht.1 ht.2
    exact (hC1.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hx)
        Set.Ioo_subset_Icc_self)
  have hrem := hfullDiff.hasDerivAt.sub (hlinHas x hx)
  have hlinDeriv := (hlinHas x hx).deriv
  rw [hlinDeriv]
  exact hrem.deriv
end
end Chemotaxis.Paper3
end


