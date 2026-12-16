-- Prove2me | Definitions.hex_8c.hex_32.Def_Chemotaxis_Paper3_IntervalDomainPhysicalFluxDerivativeExpansion
-- name    : Chemotaxis_Paper3_IntervalDomainPhysicalFluxDerivativeExpansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:10:27.939193+00:00
-- url     : https://prove2.me/theorems/8c326e62-0046-5fef-bd6d-297271524481
-- title:
--   Seven-Term Flux Derivative and Its Cosine Coefficient
-- statement:
--   Consider a classical solution on the Neumann unit interval at a time $0<t<T$ with $m=1$. Write $q$ for the physical sensitivity weight, $q_*$ for its reference value, and $z=z_1+z_2$ for the signal perturbation split. The spatial derivative of the flux remainder is
--   $$
--   q_*u_xz_{2,x}+q_*u z_{2,xx}+q_*u_xz_{1,x}+0+u_x(q-q_*)z_x+u q_xz_x+u(q-q_*)z_{xx}-q_*u_xz_{1,x}+q_*(u-u_*)z_{1,xx}+q_*u_xz_{1,x}.
--   $$
--   Equivalently, the seven terms are the derivatives of the three products $(u-u_*)q_*z_{1,x}$, $u q_*z_{2,x}$, and $u(q-q_*)z_x$. When $(u_*,v_*)$ is a constant equilibrium, the accompanying modal identity identifies the chemotaxis remainder coefficient with the corresponding cosine coefficient of the differentiated physical flux.
--
--   The derivative identity connects the physical flux to its modal representation and isolates the three factors involving second spatial derivatives of the signal.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPhysicalFluxDerivativeExpansion.lean, lines 19-206, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
import Definitions.hex_cc.hex_9f.Def_Chemotaxis_Paper3_IntervalDomainFluxRemainderDerivative
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
import Definitions.hex_30.hex_72.Def_Chemotaxis_Paper3_IntervalDomainPhysicalFluxRemainder
import Definitions.hex_c9.hex_e7.Def_Chemotaxis_Paper3_IntervalDomainSensitivityDerivative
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
open Chemotaxis.IntervalNeumannFullKernel
open scoped Topology
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On an interior positive-time slice the physical chemotaxis flux remainder
has exactly the seven-term derivative used by the route-(a) `L²` estimate. -/
theorem solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hm : p.m = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t))
      (paper3EliminatedFluxRemainderDerivativeValue
        uStar (paper3SensitivityFactor p.β vStar)
        (intervalDomainLift (u t) x - uStar)
        (deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
  let w : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let z1x : ℝ → ℝ := paper3LinearSignalGradient p uStar (u t)
  let z2x : ℝ → ℝ := paper3QuadraticSignalGradient p uStar (u t)
  let q : ℝ → ℝ := fun y =>
    paper3SensitivityFactor p.β (intervalDomainLift (v t) y)
  let zx : ℝ → ℝ := fun y => z1x y + z2x y
  let three : ℝ → ℝ :=
    paper3EliminatedFluxRemainderThreeTermProfile uStar
      (paper3SensitivityFactor p.β vStar) w z1x z2x q zx
  have hC2u : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).1
  have hC2v : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).2
  have huDiff : DifferentiableAt ℝ (intervalDomainLift (u t)) x :=
    (hC2u.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hvDiff : DifferentiableAt ℝ (intervalDomainLift (v t)) x :=
    (hC2v.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hw : HasDerivAt w (deriv (intervalDomainLift (u t)) x) x := by
    simpa [w] using huDiff.hasDerivAt.sub_const uStar
  have hz1 := paper3LinearSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hlin hx
  have hz2 := paper3QuadraticSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hquad hx
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x :=
    solution_lift_v_nonneg_Icc hsol ht x (Set.Ioo_subset_Icc_self hx)
  have hq := paper3SensitivityFactor_comp_hasDerivAt
    (beta := p.β) hvDiff.hasDerivAt (by linarith)
      (rfl : intervalDomainLift (v t) x = intervalDomainLift (v t) x)
  have hthree : HasDerivAt three
      (paper3EliminatedFluxRemainderDerivativeValue
        uStar (paper3SensitivityFactor p.β vStar)
        (intervalDomainLift (u t) x - uStar)
        (deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
    apply paper3EliminatedFluxRemainderThreeTermProfile_hasDerivAt
      hw hz1 hz2 hq (hz1.add hz2)
    all_goals rfl
  have heqOn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) y =
        three y := by
    intro y hy
    have hphys := solution_paper3ChemFluxRemainderProfileM_eq_threeTerms
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    have hgrad := solution_lift_v_deriv_eq_signalGradientComponents
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    dsimp [three, paper3EliminatedFluxRemainderThreeTermProfile,
      w, z1x, z2x, q, zx]
    rw [hphys, hm]
    simp only [Real.rpow_one]
    rw [hgrad]
    ring
  have hevent :
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) =ᶠ[𝓝 x]
        three := by
    refine Filter.eventuallyEq_of_mem
      (IsOpen.mem_nhds isOpen_Ioo hx) ?_
    intro y hy
    exact heqOn y hy
  exact hthree.congr_of_eventuallyEq hevent
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Modal identification of the route-(a) chemotaxis remainder with the
cosine coefficient of the physical differentiated flux. -/
theorem paper3ChemotaxisRemainderCoeffM_eq_fluxExpansion_cosine
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hm : p.m = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (hderivInt : IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1)
    (k : ℕ) :
    paper3ChemotaxisRemainderCoeffM p uStar vStar u v t k =
      cosineCoeffs (fun x => -p.χ₀ *
        deriv (paper3ChemFluxRemainderProfileM
          p uStar vStar (u t) (v t)) x) k := by
  let g : ℝ → ℝ :=
    paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t)
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  have hfluxCont : ContinuousOn (Chemotaxis.Paper2.IntervalDomainM.intervalFluxM
      p (u t) (v t)) (Set.Icc (0 : ℝ) 1) :=
    (Chemotaxis.Paper2.IntervalDomainM.fluxM_contDiffOn_Icc
      hsolM ht.1 ht.2).continuousOn
  have hlinGradCont := paper3LinearSignalGradient_continuous
    p uStar (u t) Hlin
  have hlinearCont : ContinuousOn
      (paper3LinearChemFluxProfile p uStar vStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    unfold paper3LinearChemFluxProfile
    fun_prop
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    exact hfluxCont.sub hlinearCont
  have hfluxInt : IntervalIntegrable
      (Chemotaxis.Paper2.IntervalDomainM.intervalFluxM p (u t) (v t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hfluxCont
  have hlinearInt : IntervalIntegrable
      (paper3LinearChemFluxProfile p uStar vStar (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinearCont
  obtain ⟨hflux0, hflux1⟩ :=
    Chemotaxis.Paper2.IntervalDomainM.fluxM_endpoint_zero hsolM ht.1 ht.2
  have hlin0 : paper3LinearChemFluxProfile p uStar vStar (u t) 0 = 0 := by
    simp [paper3LinearChemFluxProfile, paper3LinearSignalGradient]
  have hlin1 : paper3LinearChemFluxProfile p uStar vStar (u t) 1 = 0 := by
    simp [paper3LinearChemFluxProfile, paper3LinearSignalGradient]
  have hg0 : g 0 = 0 := by
    dsimp [g, paper3ChemFluxRemainderProfileM]
    rw [hflux0, hlin0, zero_sub]
    norm_num
  have hg1 : g 1 = 0 := by
    dsimp [g, paper3ChemFluxRemainderProfileM]
    rw [hflux1, hlin1, zero_sub]
    norm_num
  have hgd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (deriv g x) x := by
    intro x hx
    have h := solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion
      hsol ht hm heq Hsplit Hlin Hquad hx
    exact h.congr_deriv h.deriv.symm
  have hfreq :=
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.freq_sineInner_eq_cosineCoeffs_deriv
    (g := g) (s_g := (∅ : Set ℝ)) Set.countable_empty hgCont
    (by simpa using hgd) hderivInt hg0 hg1 k
  have hchem := paper3ChemotaxisRemainderCoeffM_eq_fluxRemainder
    p hm heq u v t k
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
    Hsplit.linear_source_sq_summable hfluxInt hlinearInt
  have hscale := cosineCoeffs_const_mul_of_intervalIntegrable
    (-p.χ₀) k hderivInt
  dsimp [g] at hfreq
  rw [hchem, hfreq, ← hscale]
end
end Chemotaxis.Paper3
end


