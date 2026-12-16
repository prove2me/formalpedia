-- Prove2me | Definitions.hex_70.hex_79.Def_Chemotaxis_Paper2_IntervalTruncatedPositiveTimeLipschitz
-- name    : Chemotaxis_Paper2_IntervalTruncatedPositiveTimeLipschitz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:51.132266+00:00
-- url     : https://prove2.me/theorems/70791a15-487b-598e-96ba-b5735706a345
-- title:
--   Positive-time spatial Lipschitz bounds for the truncated Neumann trajectory
-- statement:
--   Let $U$ be the truncated Picard limit on $[0,1]$ with existence time $T$. For every $0<t\le T$, there is a terminal window $[a,t]$ with $0<a<t$ and a constant $G\ge 0$ such that for every $s\in[a,t]$ and every $x,y\in[0,1]$,
--
--   $$
--   |U(s,x)-U(s,y)|\le G|x-y|.
--   $$
--
--   In particular, the slice at each such $t$ is Lipschitz on the closed interval. The auxiliary facts concern continuous profiles $w$ with $|w|\le M$ for $M>0$. The positive part $w_+=\max\{w,0\}$ is continuous, satisfies $|w_+|\le |w|$, and yields a truncated logistic source bounded in absolute value by $M(a+bM^\alpha)$, where here $a$ is the linear growth coefficient. A positive value of the lifted profile at a differentiability point can occur only in $(0,1)$. For the homogeneous Neumann elliptic response to the clipped profile, one plus the lifted response is strictly positive, and the signed-profile elliptic identity supplies interior derivative bounds for the response gradient. The lifted truncated flux $Q$ is continuous on $[0,1]$, vanishes at both endpoints, and has zero derivative value outside $(0,1)$ and wherever the lifted profile is nonpositive. At a point where the lifted profile is differentiable whenever it is positive, bounds $G$, $\Gamma$, and $H$ on the profile derivative, the response gradient, and the elliptic Laplacian contribution, respectively, give $|Q'|\le MH+\beta M\Gamma^2+\Gamma G$. If the lifted profile is differentiable throughout $(0,1)$, the flux is differentiable there away from zeros with nonzero profile derivative. A uniform flux derivative bound on $[0,1]$ supplies the regularity for spatial integration by parts. Further auxiliary facts give measurability of the windowed source under joint measurability and the required slice regularity and bounds, and show that a product has derivative zero at a common zero if one factor is continuous and the other is differentiable there.
--
--   The window estimate supplies one spatial Lipschitz bound for every slice in a terminal positive-time interval, rather than only a bound at its right endpoint. The flux estimates supply the spatial regularity and measurability needed for the truncated chemotactic source.
-- source:
--   Chemotaxis/Paper2/IntervalTruncatedPositiveTimeLipschitz.lean, lines 79-1554, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_25.Def_Chemotaxis_Paper2_IntervalResolverWeakODETransfer
import Definitions.hex_b1.hex_7f.Def_Chemotaxis_Paper2_IntervalTransversalZeroSet
import Definitions.hex_e6.hex_b3.Def_Chemotaxis_Paper2_IntervalTruncatedGradientWindowChain
import Definitions.hex_62.hex_81.Def_Chemotaxis_Paper2_IntervalTruncatedPositiveTimeGradientAtoms
import Definitions.hex_60.hex_a7.Def_Chemotaxis_Paper2_IntervalTruncatedWindowLipschitzLimit
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Asymptotics
open scoped BigOperators Topology Real
noncomputable section
namespace Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure intervalSet)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
open Chemotaxis.IntervalConjugateCosineSeries (intervalSineInner)
open Chemotaxis.Paper2.BFormPositiveDatumNegPart (truncatedChemFluxLifted truncatedLogisticLocal truncatedLogisticLifted
  truncatedConjugatePicardIter truncatedConjugatePicardIter_ball
  truncatedConjugatePicardIter_geometric truncatedConjugatePicardLimit
  truncatedConjugatePicardIter_pointwise_convergent TruncatedConjugateMildExistenceData
  TruncatedConjugateMildSolutionData truncatedConjugateMildSolutionData_of_data)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.CosineParsevalTransfer (unitIntervalEvenReflection)
open Chemotaxis.HeatKernelGradientEstimates (unitIntervalNeumannCosineCoeff unitIntervalNeumannCosineCoeff_l2_bound)
open Chemotaxis.PDE.ResolventEstimate (coeffL2Energy coeffL2Norm)
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open Chemotaxis.Paper2.TruncatedGradientWindow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem lift_continuousOn_Icc_of_continuous_from_a2e902fb7e
    {g : intervalDomainPoint → ℝ} (hg : Continuous g) :
    ContinuousOn (intervalDomainLift g) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hres : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift g) = g := by
    funext z
    obtain ⟨z, hz⟩ := z
    change intervalDomainLift g z = g ⟨z, hz⟩
    rw [intervalDomainLift, dif_pos hz]
  rw [hres]
  exact hg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem intervalDomainLift_continuousAt_of_continuous_of_mem_Ioo_prime
    {w : intervalDomainPoint → ℝ} (hw : Continuous w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (intervalDomainLift w) x := by
  have hUcont : ContinuousOn (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) :=
    _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_a2e902fb7e hw
  have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self
  exact hUcont.continuousAt hIcc_nhds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem hasDerivAt_mul_zero_of_continuousAt_zero_hasDerivAt_zero
    {a b : ℝ → ℝ} {x b' : ℝ}
    (ha : ContinuousAt a x) (hax : a x = 0)
    (hb : HasDerivAt b b' x) (hbx : b x = 0) :
    HasDerivAt (fun y : ℝ => a y * b y) 0 x := by
  rw [hasDerivAt_iff_isLittleO]
  have ha_o : a =o[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
    refine (isLittleO_one_iff ℝ).2 ?_
    rw [← hax]
    exact ha
  have hb_O : b =O[𝓝 x] fun y : ℝ => y - x := by
    simpa [hbx] using hb.isBigO_sub
  have hmul : (fun y : ℝ => a y * b y) =o[𝓝 x] fun y : ℝ => y - x := by
    simpa using ha_o.mul_isBigO hb_O
  simpa [hax, hbx] using hmul
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem positivePart_le_abs_prime (r : ℝ) :
    positivePart r ≤ |r| := by
  by_cases hr : 0 ≤ r
  · simp [positivePart, hr, abs_of_nonneg hr]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    simp [positivePart, hr', abs_of_nonpos hr']
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem positivePart_slice_continuous
    {w : intervalDomainPoint → ℝ} (hw_cont : Continuous w) :
    Continuous (fun x => positivePart (w x)) := by
  simpa [positivePart] using hw_cont.max continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem positivePart_slice_abs_le_of_abs_ball
    {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M) :
    ∀ x : intervalDomainPoint, |positivePart (w x)| ≤ M := by
  intro x
  rw [abs_of_nonneg (positivePart_nonneg (w x))]
  exact (positivePart_le_abs_prime (w x)).trans (hball x)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedLogisticLocal_abs_le_of_abs_le_prime
    (p : CM2Params) {M r : ℝ} (hM : 0 < M) (hr : |r| ≤ M) :
    |truncatedLogisticLocal p r| ≤
      M * (p.a + p.b * M ^ p.α) := by
  have hM_nonneg : 0 ≤ M := hM.le
  have hpp_nonneg : 0 ≤ positivePart r := positivePart_nonneg r
  have hpp_le_M : positivePart r ≤ M :=
    (positivePart_le_abs_prime r).trans hr
  have hpow_nonneg : 0 ≤ (positivePart r) ^ p.α :=
    Real.rpow_nonneg hpp_nonneg _
  have hpow_le : (positivePart r) ^ p.α ≤ M ^ p.α :=
    Real.rpow_le_rpow hpp_nonneg hpp_le_M p.hα.le
  have hinner :
      |p.a - p.b * (positivePart r) ^ p.α|
        ≤ p.a + p.b * M ^ p.α := by
    calc
      |p.a - p.b * (positivePart r) ^ p.α|
          ≤ |p.a| + |p.b * (positivePart r) ^ p.α| := abs_sub _ _
      _ = p.a + p.b * (positivePart r) ^ p.α := by
          rw [abs_of_nonneg p.ha, abs_mul, abs_of_nonneg p.hb,
            abs_of_nonneg hpow_nonneg]
      _ ≤ p.a + p.b * M ^ p.α := by
          exact add_le_add (le_refl p.a)
            (mul_le_mul_of_nonneg_left hpow_le p.hb)
  calc
    |truncatedLogisticLocal p r|
        = |r| * |p.a - p.b * (positivePart r) ^ p.α| := by
          simp [truncatedLogisticLocal, abs_mul]
    _ ≤ M * (p.a + p.b * M ^ p.α) :=
        mul_le_mul hr hinner (abs_nonneg _) hM_nonneg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Product-rule envelope for the truncated chemotaxis flux.

This is the analytic frontier used by the positive-time gradient bootstrap:
bounded iterate, an iterate-gradient envelope, resolver-gradient envelope
`Γ`, and resolver weak-Laplacian envelope `H` give
`|Q'| ≤ M H + β M Γ² + Γ G`. -/
 theorem truncatedChemFluxLifted_deriv_abs_le_of_ball_grad
    (p : CM2Params) {w : intervalDomainPoint → ℝ}
    {M Γ H G Q QDen : ℝ}
    (hM : 0 < M)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    (hgrad : ∀ x : ℝ, |deriv (intervalDomainLift w) x| ≤ G)
    (y : ℝ)
    {dpos gp q qDen : ℝ}
    (hderiv :
      deriv (truncatedChemFluxLifted p w) y =
        dpos * resolverGradReal p (fun x => positivePart (w x)) y * q
          + positivePart (intervalDomainLift w y) * gp * q
          - p.β * positivePart (intervalDomainLift w y)
              * (resolverGradReal p (fun x => positivePart (w x)) y) ^ 2 * qDen)
    (hdpos : |dpos| ≤ |deriv (intervalDomainLift w) y|)
    (hgradR : |resolverGradReal p (fun x => positivePart (w x)) y| ≤ Γ)
    (hgp : |gp| ≤ H)
    (hq : |q| ≤ Q)
    (hqDen : |qDen| ≤ QDen) :
    (|deriv (truncatedChemFluxLifted p w) y| ≤
      (M * H * Q + p.β * M * Γ ^ 2 * QDen) + Γ * G * Q) := by
  have hUpos_abs :
      |positivePart (intervalDomainLift w y)| ≤ M := by
    have hlift_abs : |intervalDomainLift w y| ≤ M := by
      by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · simp only [intervalDomainLift, dif_pos hy]
        exact hball ⟨y, hy⟩
      · simp only [intervalDomainLift, dif_neg hy, abs_zero]
        exact hM.le
    rw [abs_of_nonneg (positivePart_nonneg _)]
    exact (positivePart_le_abs_prime (intervalDomainLift w y)).trans hlift_abs
  have hdG : |dpos| ≤ G := hdpos.trans (hgrad y)
  have hG_nonneg : 0 ≤ G := (abs_nonneg dpos).trans hdG
  have hΓ_nonneg : 0 ≤ Γ :=
    (abs_nonneg (resolverGradReal p (fun x => positivePart (w x)) y)).trans hgradR
  have hH_nonneg : 0 ≤ H := (abs_nonneg gp).trans hgp
  have hterm₁ :
      |dpos * resolverGradReal p (fun x => positivePart (w x)) y * q| ≤
        Γ * G * Q := by
    have hprod :
        |dpos| * |resolverGradReal p (fun x => positivePart (w x)) y| ≤ G * Γ :=
      mul_le_mul hdG hgradR (abs_nonneg _) hG_nonneg
    calc
      |dpos * resolverGradReal p (fun x => positivePart (w x)) y * q|
          = |dpos| * |resolverGradReal p (fun x => positivePart (w x)) y| * |q| := by
            rw [abs_mul, abs_mul]
      _ ≤ G * Γ * Q :=
            mul_le_mul hprod hq (abs_nonneg _)
              (mul_nonneg hG_nonneg hΓ_nonneg)
      _ = Γ * G * Q := by ring
  have hterm₂ :
      |positivePart (intervalDomainLift w y) * gp * q| ≤ M * H * Q := by
    have hprod :
        |positivePart (intervalDomainLift w y)| * |gp| ≤ M * H :=
      mul_le_mul hUpos_abs hgp (abs_nonneg _) hM.le
    calc
      |positivePart (intervalDomainLift w y) * gp * q|
          = |positivePart (intervalDomainLift w y)| * |gp| * |q| := by
            rw [abs_mul, abs_mul]
      _ ≤ M * H * Q :=
            mul_le_mul hprod hq (abs_nonneg _)
              (mul_nonneg hM.le hH_nonneg)
      _ = M * H * Q := by ring
  have hgradR_sq :
      |resolverGradReal p (fun x => positivePart (w x)) y| ^ 2 ≤ Γ ^ 2 := by
    nlinarith [hgradR,
      abs_nonneg (resolverGradReal p (fun x => positivePart (w x)) y), hΓ_nonneg,
      sq_nonneg (Γ - |resolverGradReal p (fun x => positivePart (w x)) y|)]
  have hterm₃ :
      |p.β * positivePart (intervalDomainLift w y)
          * (resolverGradReal p (fun x => positivePart (w x)) y) ^ 2 * qDen|
        ≤ p.β * M * Γ ^ 2 * QDen := by
    have hβU :
        p.β * |positivePart (intervalDomainLift w y)| ≤ p.β * M :=
      mul_le_mul_of_nonneg_left hUpos_abs p.hβ
    have hβU_nonneg :
        0 ≤ p.β * |positivePart (intervalDomainLift w y)| :=
      mul_nonneg p.hβ (abs_nonneg _)
    have hβUg :
        p.β * |positivePart (intervalDomainLift w y)|
            * |resolverGradReal p (fun x => positivePart (w x)) y| ^ 2
          ≤ p.β * M * Γ ^ 2 :=
      mul_le_mul hβU hgradR_sq (sq_nonneg _)
        (mul_nonneg p.hβ hM.le)
    have hβMg_nonneg : 0 ≤ p.β * M * Γ ^ 2 :=
      mul_nonneg (mul_nonneg p.hβ hM.le) (sq_nonneg _)
    have hsq_abs :
        |(resolverGradReal p (fun x => positivePart (w x)) y) ^ 2|
          = |resolverGradReal p (fun x => positivePart (w x)) y| ^ 2 := by
      rw [pow_two, abs_mul, pow_two]
    calc
      |p.β * positivePart (intervalDomainLift w y)
          * (resolverGradReal p (fun x => positivePart (w x)) y) ^ 2 * qDen|
          = p.β * |positivePart (intervalDomainLift w y)|
              * |resolverGradReal p (fun x => positivePart (w x)) y| ^ 2 * |qDen| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg p.hβ, hsq_abs]
      _ ≤ p.β * M * Γ ^ 2 * QDen :=
            mul_le_mul hβUg hqDen (abs_nonneg _) hβMg_nonneg
      _ = p.β * M * Γ ^ 2 * QDen := by ring
  set A : ℝ := dpos * resolverGradReal p (fun x => positivePart (w x)) y * q
  set B : ℝ := positivePart (intervalDomainLift w y) * gp * q
  set C : ℝ :=
    p.β * positivePart (intervalDomainLift w y)
      * (resolverGradReal p (fun x => positivePart (w x)) y) ^ 2 * qDen
  have htri : |A + B - C| ≤ |A| + |B| + |C| := by
    calc
      |A + B - C| = |(A + B) + -C| := by ring_nf
      _ ≤ |A + B| + |-C| := abs_add_le _ _
      _ = |A + B| + |C| := by rw [abs_neg]
      _ ≤ (|A| + |B|) + |C| := by
            simpa [add_assoc, add_comm, add_left_comm] using
              add_le_add_left (abs_add_le A B) |C|
      _ = |A| + |B| + |C| := by ring
  calc
    |deriv (truncatedChemFluxLifted p w) y|
        = |A + B - C| := by
          rw [hderiv]
    _ ≤ |A| + |B| + |C| := htri
    _ ≤ Γ * G * Q + M * H * Q + p.β * M * Γ ^ 2 * QDen := by
          exact add_le_add (add_le_add hterm₁ hterm₂) hterm₃
    _ = (M * H * Q + p.β * M * Γ ^ 2 * QDen) + Γ * G * Q := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedChemFluxLifted_deriv_eq_zero_off_Ioo
    (p : CM2Params) (w : intervalDomainPoint → ℝ) {y : ℝ}
    (hy : y ∉ Set.Ioo (0 : ℝ) 1) :
    deriv (truncatedChemFluxLifted p w) y = 0 := by
  let F : intervalDomainPoint → ℝ := fun x =>
    positivePart (w x) * resolverGradReal p (fun z => positivePart (w z)) x.1
      / (1 + intervalDomainLift
          (Chemotaxis.PDE.intervalNeumannResolverR p
            (fun z => positivePart (w z))) x.1) ^ p.β
  have hflux_eq : truncatedChemFluxLifted p w = intervalDomainLift F := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp [truncatedChemFluxLifted, F, intervalDomainLift, hz]
    · simp [truncatedChemFluxLifted, intervalDomainLift, hz, positivePart]
  let Uconst : ℝ → intervalDomainPoint → ℝ := fun _ => F
  rcases lt_or_ge y 0 with hy0 | hy0
  · have hzero :
        deriv (intervalDomainLift (Uconst 0)) y = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_on_Iio
          Uconst 0 hy0)
    simpa [hflux_eq, Uconst] using hzero
  rcases lt_or_ge 1 y with hy1 | hy1
  · have hzero :
        deriv (intervalDomainLift (Uconst 0)) y = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_on_Ioi
          Uconst 0 hy1)
    simpa [hflux_eq, Uconst] using hzero
  rcases eq_or_lt_of_le hy0 with hy_eq | hy_pos
  · subst y
    have hzero :
        deriv (intervalDomainLift (Uconst 0)) 0 = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_at_left
          Uconst 0)
    simpa [hflux_eq, Uconst] using hzero
  rcases eq_or_lt_of_le hy1 with hy_eq | hy_lt_one
  · subst y
    have hzero :
        deriv (intervalDomainLift (Uconst 0)) 1 = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_at_right
          Uconst 0)
    simpa [hflux_eq, Uconst] using hzero
  · exact False.elim (hy ⟨hy_pos, hy_lt_one⟩)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Signed ODE bridge for the resolver gradient.  The nonnegative bridge exists
in `IntervalResolverWeakLapBound`; the signed Picard iterates need the same
elliptic derivative identity with only the source value bounded by the `M`-ball. -/
 theorem resolverGradReal_hasDerivAt_signed_ellipticBound_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    {y : ℝ} (hyIoo : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ src : ℝ,
      HasDerivAt (fun z : ℝ => resolverGradReal p w z)
        (p.μ * (∑' k : ℕ,
          (Chemotaxis.PDE.intervalNeumannResolverCoeff p w k).re *
            Real.cos ((k : ℝ) * Real.pi * y)) - src) y
      ∧ |src| ≤ p.ν * M ^ p.γ := by
  have _ := hM
  refine ⟨Chemotaxis.IntervalResolverWeakBounds.resolverSignedSourceReal p w y, ?_, ?_⟩
  · have hUcont : ContinuousOn (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) :=
      _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_a2e902fb7e hw_cont
    have hder :=
      Chemotaxis.IntervalResolverWeakBounds.resolverGradReal_hasDerivAt_signedLap_of_continuousOn
        (p := p) (u := w) hUcont hyIoo
    simpa [Chemotaxis.IntervalResolverWeakBounds.resolverValueSeriesReal,
      Chemotaxis.IntervalResolverWeakBounds.resolverSignedSourceReal,
      unitIntervalCosineMode] using hder
  · have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
    have hlift_abs : |intervalDomainLift w y| ≤ M := by
      simpa [intervalDomainLift, hyIcc] using hball ⟨y, hyIcc⟩
    have hpow_abs :
        |intervalDomainLift w y ^ p.γ| ≤ |intervalDomainLift w y| ^ p.γ :=
      Real.abs_rpow_le_abs_rpow _ _
    have hpow_le : |intervalDomainLift w y| ^ p.γ ≤ M ^ p.γ :=
      Real.rpow_le_rpow (abs_nonneg _) hlift_abs p.hγ.le
    calc
      |Chemotaxis.IntervalResolverWeakBounds.resolverSignedSourceReal p w y|
          = |p.ν * intervalDomainLift w y ^ p.γ| := by
              rfl
      _ = p.ν * |intervalDomainLift w y ^ p.γ| := by
              rw [abs_mul, abs_of_pos p.hν]
      _ ≤ p.ν * (|intervalDomainLift w y| ^ p.γ) :=
              mul_le_mul_of_nonneg_left hpow_abs p.hν.le
      _ ≤ p.ν * M ^ p.γ :=
              mul_le_mul_of_nonneg_left hpow_le p.hν.le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem resolverGrad_deriv_abs_le_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    {y : ℝ} (hyIoo : y ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun z : ℝ => resolverGradReal p w z) y| ≤
      p.μ * (Real.sqrt (∑' k : ℕ,
        (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
          * (2 * (p.ν * M ^ p.γ)))
        + p.ν * M ^ p.γ := by
  classical
  let V : ℝ := ∑' k : ℕ,
    (Chemotaxis.PDE.intervalNeumannResolverCoeff p w k).re *
      Real.cos ((k : ℝ) * Real.pi * y)
  have hV :
      |V| ≤
        Real.sqrt (∑' k : ℕ,
          (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
          * (2 * (p.ν * M ^ p.γ)) := by
    simpa [V] using resolverValueSeries_abs_le_of_abs_ball p hM hw_cont hball y
  obtain ⟨src, hderiv, hsrc⟩ :=
    resolverGradReal_hasDerivAt_signed_ellipticBound_of_abs_ball
      p hM hw_cont hball hyIoo
  have hderiv_eq :
      deriv (fun z : ℝ => resolverGradReal p w z) y = p.μ * V - src := by
    simpa [V] using hderiv.deriv
  rw [hderiv_eq]
  calc
    |p.μ * V - src| ≤ |p.μ * V| + |src| := abs_sub _ _
    _ = p.μ * |V| + |src| := by
        rw [abs_mul, abs_of_pos p.hμ]
    _ ≤ p.μ * (Real.sqrt (∑' k : ℕ,
          (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
            * (2 * (p.ν * M ^ p.γ)))
          + p.ν * M ^ p.γ :=
        add_le_add (mul_le_mul_of_nonneg_left hV p.hμ.le) hsrc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem intervalDomainLift_pos_mem_Ioo_of_differentiableAt
    {w : intervalDomainPoint → ℝ} {y : ℝ}
    (hpos : 0 < intervalDomainLift w y)
    (hdiff : DifferentiableAt ℝ (intervalDomainLift w) y) :
    y ∈ Set.Ioo (0 : ℝ) 1 := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hy
    have hzero : intervalDomainLift w y = 0 := by
      simp [intervalDomainLift, hy]
    linarith
  have hy0 : y ≠ 0 := by
    intro hy_eq
    subst y
    have hne : intervalDomainLift w 0 ≠ 0 := ne_of_gt hpos
    have hcont : ContinuousAt (intervalDomainLift w) 0 := hdiff.continuousAt
    have hlim : Filter.Tendsto (intervalDomainLift w)
        (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds (intervalDomainLift w 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Filter.Tendsto (intervalDomainLift w)
        (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Iio 0, self_mem_nhdsWithin, fun z hz => ?_⟩
      have hmem : z ∉ Set.Icc (0 : ℝ) 1 :=
        fun hmem => absurd hmem.1 (not_le.mpr hz)
      simp [intervalDomainLift, hmem]
    exact hne (tendsto_nhds_unique hlim hzero)
  have hy1 : y ≠ 1 := by
    intro hy_eq
    subst y
    have hne : intervalDomainLift w 1 ≠ 0 := ne_of_gt hpos
    have hcont : ContinuousAt (intervalDomainLift w) 1 := hdiff.continuousAt
    have hlim : Filter.Tendsto (intervalDomainLift w)
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (intervalDomainLift w 1)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Filter.Tendsto (intervalDomainLift w)
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioi 1, self_mem_nhdsWithin, fun z hz => ?_⟩
      have hmem : z ∉ Set.Icc (0 : ℝ) 1 :=
        fun hmem => absurd hmem.2 (not_le.mpr hz)
      simp [intervalDomainLift, hmem]
    exact hne (tendsto_nhds_unique hlim hzero)
  exact ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hy0), lt_of_le_of_ne hyIcc.2 hy1⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem resolverR_lift_one_add_pos_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ}
    (hw_cont : Continuous w)
    (y : ℝ) :
    0 < 1 + intervalDomainLift
      (Chemotaxis.PDE.intervalNeumannResolverR p
        (fun x => positivePart (w x))) y := by
  have hR_nonneg :=
    resolverR_positivePart_lift_nonneg_of_continuous p hw_cont y
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem resolverR_lift_one_add_nonneg_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ}
    (hw_cont : Continuous w)
    (y : ℝ) :
    0 ≤ 1 + intervalDomainLift
      (Chemotaxis.PDE.intervalNeumannResolverR p
        (fun x => positivePart (w x))) y :=
  (resolverR_lift_one_add_pos_of_abs_ball
    (p := p) (w := w) hw_cont y).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn) in
 theorem truncatedChemFluxLifted_deriv_zero_of_lift_nonpos_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    {y : ℝ}
    (hy_nonpos : intervalDomainLift w y ≤ 0) :
    deriv (truncatedChemFluxLifted p w) y = 0 := by
  classical
  let wPos : intervalDomainPoint → ℝ := fun x => positivePart (w x)
  have hwPos_cont : Continuous wPos := by
    simpa [wPos] using positivePart_slice_continuous hw_cont
  have hwPos_ball : ∀ x : intervalDomainPoint, |wPos x| ≤ M := by
    simpa [wPos] using positivePart_slice_abs_le_of_abs_ball hball
  by_cases hyIoo : y ∈ Set.Ioo (0 : ℝ) 1
  · have hw_lift_cont :
        ContinuousAt (intervalDomainLift w) y :=
      intervalDomainLift_continuousAt_of_continuous_of_mem_Ioo_prime hw_cont hyIoo
    by_cases hy_neg : intervalDomainLift w y < 0
    · have hneg_ev :
          ∀ᶠ z in 𝓝 y, intervalDomainLift w z < 0 :=
        hw_lift_cont.tendsto.eventually (isOpen_Iio.mem_nhds hy_neg)
      have hflux_zero_ev :
          truncatedChemFluxLifted p w =ᶠ[𝓝 y] fun _ : ℝ => 0 := by
        filter_upwards [hneg_ev] with z hz
        simp [truncatedChemFluxLifted, positivePart_eq_zero_of_nonpos hz.le]
      rw [hflux_zero_ev.deriv_eq]
      simp
    · have hy_zero : intervalDomainLift w y = 0 :=
        le_antisymm hy_nonpos (le_of_not_gt hy_neg)
      let R : ℝ → ℝ :=
        fun z => intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) z
      let g : ℝ → ℝ := fun z => resolverGradReal p wPos z
      let a : ℝ → ℝ := fun z => positivePart (intervalDomainLift w z)
      let den : ℝ → ℝ := fun z => (1 + R z) ^ p.β
      let A : ℝ → ℝ := fun z => g z / den z
      have hflux_eq : truncatedChemFluxLifted p w =
          fun z : ℝ => a z * A z := by
        funext z
        simp [truncatedChemFluxLifted, a, A, den, g, R, wPos, mul_div_assoc]
      have hbase_pos : 0 < 1 + R y := by
        simpa [R] using resolverR_lift_one_add_pos_of_abs_ball
          (p := p) (w := w) hw_cont y
      obtain ⟨_src, hg_raw, _hsrc⟩ :=
        resolverGradReal_hasDerivAt_signed_ellipticBound_of_abs_ball
          (p := p) (w := wPos) (M := M) hM hwPos_cont hwPos_ball hyIoo
      have hg_has : HasDerivAt g (deriv g y) y := by
        simpa [g, hg_raw.deriv] using hg_raw
      have hUcont : ContinuousOn (intervalDomainLift wPos) (Set.Icc (0 : ℝ) 1) :=
        _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_a2e902fb7e hwPos_cont
      have hR_has : HasDerivAt R (g y) y := by
        simpa [R, g] using
          intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
            (p := p) (u := wPos) hUcont hyIoo
      have hbase_has : HasDerivAt (fun z : ℝ => 1 + R z) (g y) y :=
        hR_has.const_add 1
      have hden_has : HasDerivAt den
          (g y * p.β * (1 + R y) ^ (p.β - 1)) y := by
        simpa [den, sub_eq_add_neg] using
          hbase_has.rpow_const (p := p.β) (Or.inl (ne_of_gt hbase_pos))
      have hden_ne : den y ≠ 0 := by
        dsimp [den]
        exact ne_of_gt (Real.rpow_pos_of_pos hbase_pos p.β)
      have hA_has_exists : ∃ A' : ℝ, HasDerivAt A A' y := by
        exact ⟨_, hg_has.div hden_has hden_ne⟩
      obtain ⟨A', hA_has⟩ := hA_has_exists
      have hA_cont : ContinuousAt A y := hA_has.continuousAt
      by_cases hA_pos : 0 < A y
      · have hA_pos_ev : ∀ᶠ z in 𝓝 y, 0 < A z :=
          hA_cont.tendsto.eventually (isOpen_Ioi.mem_nhds hA_pos)
        have hmin : IsLocalMin (truncatedChemFluxLifted p w) y := by
          unfold IsLocalMin IsMinFilter
          filter_upwards [hA_pos_ev] with z hz
          have hz_nonneg : 0 ≤ truncatedChemFluxLifted p w z := by
            rw [hflux_eq]
            exact mul_nonneg (positivePart_nonneg _) hz.le
          have hy_val : truncatedChemFluxLifted p w y = 0 := by
            rw [hflux_eq]
            simp [a, hy_zero,
              positivePart_eq_zero_of_nonpos (le_refl (0 : ℝ))]
          linarith
        exact hmin.deriv_eq_zero
      · by_cases hA_neg : A y < 0
        · have hA_neg_ev : ∀ᶠ z in 𝓝 y, A z < 0 :=
            hA_cont.tendsto.eventually (isOpen_Iio.mem_nhds hA_neg)
          have hmax : IsLocalMax (truncatedChemFluxLifted p w) y := by
            unfold IsLocalMax IsMaxFilter
            filter_upwards [hA_neg_ev] with z hz
            have hz_nonpos : truncatedChemFluxLifted p w z ≤ 0 := by
              rw [hflux_eq]
              exact mul_nonpos_of_nonneg_of_nonpos (positivePart_nonneg _) hz.le
            have hy_val : truncatedChemFluxLifted p w y = 0 := by
              rw [hflux_eq]
              simp [a, hy_zero,
                positivePart_eq_zero_of_nonpos (le_refl (0 : ℝ))]
            linarith
          exact hmax.deriv_eq_zero
        · have hA_zero : A y = 0 :=
            le_antisymm (le_of_not_gt hA_pos) (le_of_not_gt hA_neg)
          have ha_cont : ContinuousAt a y := by
            have hpos_cont : Continuous fun r : ℝ => positivePart r := by
              simpa [positivePart] using (continuous_id.max continuous_const)
            exact hpos_cont.continuousAt.comp hw_lift_cont
          have ha_zero : a y = 0 := by
            simp [a, hy_zero,
              positivePart_eq_zero_of_nonpos (le_refl (0 : ℝ))]
          have hprod_has :
              HasDerivAt (fun z : ℝ => a z * A z) 0 y :=
            hasDerivAt_mul_zero_of_continuousAt_zero_hasDerivAt_zero
              ha_cont ha_zero hA_has hA_zero
          have hflux_has :
              HasDerivAt (truncatedChemFluxLifted p w) 0 y := by
            rw [hflux_eq]
            exact hprod_has
          exact hflux_has.deriv
  · exact truncatedChemFluxLifted_deriv_eq_zero_off_Ioo
      (p := p) (w := w) hyIoo
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn) in
 theorem truncatedChemFluxLifted_deriv_product_rule_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    (y : ℝ)
    (hdiff : 0 < intervalDomainLift w y →
      DifferentiableAt ℝ (intervalDomainLift w) y) :
    ∃ dpos gp : ℝ,
      deriv (truncatedChemFluxLifted p w) y =
        dpos * resolverGradReal p (fun x => positivePart (w x)) y *
            (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p
              (fun x => positivePart (w x))) y) ^ (-p.β)
          + positivePart (intervalDomainLift w y) * gp *
            (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p
              (fun x => positivePart (w x))) y) ^ (-p.β)
          - p.β * positivePart (intervalDomainLift w y)
              * (resolverGradReal p (fun x => positivePart (w x)) y) ^ 2 *
            (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p
              (fun x => positivePart (w x))) y) ^ (-p.β - 1)
      ∧ |dpos| ≤ |deriv (intervalDomainLift w) y|
      ∧ gp = deriv
        (fun z : ℝ => resolverGradReal p (fun x => positivePart (w x)) z) y := by
  classical
  let wPos : intervalDomainPoint → ℝ := fun x => positivePart (w x)
  have hwPos_cont : Continuous wPos := by
    simpa [wPos] using positivePart_slice_continuous hw_cont
  have hwPos_ball : ∀ x : intervalDomainPoint, |wPos x| ≤ M := by
    simpa [wPos] using positivePart_slice_abs_le_of_abs_ball hball
  by_cases hpos : 0 < intervalDomainLift w y
  · let R : ℝ → ℝ :=
      fun z => intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) z
    let g : ℝ → ℝ := fun z => resolverGradReal p wPos z
    let a : ℝ → ℝ := fun z => positivePart (intervalDomainLift w z)
    let q : ℝ → ℝ := fun z => (1 + R z) ^ (-p.β)
    have hdw : DifferentiableAt ℝ (intervalDomainLift w) y := hdiff hpos
    have hflux_eq : truncatedChemFluxLifted p w =
        fun z => a z * g z * q z := by
      funext z
      have hbase_nonneg : 0 ≤ 1 + R z := by
        simpa [R] using resolverR_lift_one_add_nonneg_of_abs_ball
          (p := p) (w := w) hw_cont z
      unfold truncatedChemFluxLifted
      rw [div_eq_mul_inv, ← Real.rpow_neg hbase_nonneg]
    have hpos_ev : ∀ᶠ z in nhds y, 0 < intervalDomainLift w z :=
      hdw.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    have ha_eq : a =ᶠ[nhds y] intervalDomainLift w := by
      filter_upwards [hpos_ev] with z hz
      exact positivePart_eq_self_of_nonneg (le_of_lt hz)
    have ha_has : HasDerivAt a (deriv (intervalDomainLift w) y) y :=
      (Filter.EventuallyEq.hasDerivAt_iff ha_eq).2 hdw.hasDerivAt
    have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
      intervalDomainLift_pos_mem_Ioo_of_differentiableAt hpos hdw
    obtain ⟨src, hg_raw, _hsrc⟩ :=
      resolverGradReal_hasDerivAt_signed_ellipticBound_of_abs_ball
        (p := p) (w := wPos) (M := M) hM hwPos_cont hwPos_ball hyIoo
    have hg_has : HasDerivAt g (deriv g y) y := by
      simpa [g, hg_raw.deriv] using hg_raw
    have hUcont : ContinuousOn (intervalDomainLift wPos) (Set.Icc (0 : ℝ) 1) :=
      _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_a2e902fb7e hwPos_cont
    have hR_has : HasDerivAt R (g y) y := by
      simpa [R, g] using
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          (p := p) (u := wPos) hUcont hyIoo
    have hbase_has : HasDerivAt (fun z : ℝ => 1 + R z) (g y) y :=
      hR_has.const_add 1
    have hbase_pos : 0 < 1 + R y := by
      simpa [R] using resolverR_lift_one_add_pos_of_abs_ball
        (p := p) (w := w) hw_cont y
    have hq_has :
        HasDerivAt q (g y * (-p.β) * (1 + R y) ^ (-p.β - 1)) y := by
      simpa [q, sub_eq_add_neg] using
        hbase_has.rpow_const (p := -p.β) (Or.inl (ne_of_gt hbase_pos))
    have hag_has : HasDerivAt (fun z : ℝ => a z * g z)
        (deriv (intervalDomainLift w) y * g y + a y * deriv g y) y := by
      exact ha_has.mul hg_has
    have hprod_has : HasDerivAt (fun z : ℝ => a z * g z * q z)
        ((deriv (intervalDomainLift w) y * g y + a y * deriv g y) * q y
          + (a y * g y) * (g y * (-p.β) * (1 + R y) ^ (-p.β - 1))) y := by
      exact hag_has.mul hq_has
    refine ⟨deriv (intervalDomainLift w) y, deriv g y, ?_, le_rfl, rfl⟩
    rw [hflux_eq, hprod_has.deriv]
    simp [a, g, q, R]
    ring
  · have hy_nonpos : intervalDomainLift w y ≤ 0 := le_of_not_gt hpos
    refine ⟨0, deriv (fun z : ℝ => resolverGradReal p wPos z) y, ?_, ?_, ?_⟩
    · have hflux_zero :
          deriv (truncatedChemFluxLifted p w) y = 0 :=
        truncatedChemFluxLifted_deriv_zero_of_lift_nonpos_of_abs_ball
          (p := p) (w := w) (M := M) hM hw_cont hball hy_nonpos
      have hpp_zero : positivePart (intervalDomainLift w y) = 0 :=
        positivePart_eq_zero_of_nonpos hy_nonpos
      simp [hflux_zero, hpp_zero]
    · simp
    · rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedChemFluxLifted_deriv_terms_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    (y : ℝ)
    (hdiff : 0 < intervalDomainLift w y →
      DifferentiableAt ℝ (intervalDomainLift w) y) :
    ∃ dpos gp q qDen : ℝ,
      deriv (truncatedChemFluxLifted p w) y =
        dpos * resolverGradReal p (fun x => positivePart (w x)) y * q
          + positivePart (intervalDomainLift w y) * gp * q
          - p.β * positivePart (intervalDomainLift w y)
              * (resolverGradReal p (fun x => positivePart (w x)) y) ^ 2 * qDen
      ∧ |dpos| ≤ |deriv (intervalDomainLift w) y|
      ∧ |resolverGradReal p (fun x => positivePart (w x)) y| ≤
          Real.sqrt (∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2)
            * (2 * (p.ν * M ^ p.γ))
      ∧ |gp| ≤
          p.μ * (Real.sqrt (∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
              * (2 * (p.ν * M ^ p.γ)))
            + p.ν * M ^ p.γ
      ∧ |q| ≤ 1
      ∧ |qDen| ≤ 1 := by
  classical
  let wPos : intervalDomainPoint → ℝ := fun x => positivePart (w x)
  have hwPos_cont : Continuous wPos := by
    simpa [wPos] using positivePart_slice_continuous hw_cont
  have hwPos_ball : ∀ x : intervalDomainPoint, |wPos x| ≤ M := by
    simpa [wPos] using positivePart_slice_abs_le_of_abs_ball hball
  let q : ℝ :=
    (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y) ^ (-p.β)
  let qDen : ℝ :=
    (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y) ^
      (-p.β - 1)
  have hbase_pos :
      0 < 1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y := by
    simpa [wPos] using
    resolverR_lift_one_add_pos_of_abs_ball
      (p := p) (w := w) hw_cont y
  have hbase_one :
      1 ≤ 1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y := by
    have hR_nonneg :=
      resolverR_positivePart_lift_nonneg_of_continuous p hw_cont y
    simpa [wPos] using (show
      1 ≤ 1 + intervalDomainLift
        (Chemotaxis.PDE.intervalNeumannResolverR p
          (fun x => positivePart (w x))) y by linarith)
  have hgrad_bound :
      |resolverGradReal p wPos y| ≤
        Real.sqrt (∑' k : ℕ,
          (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2)
          * (2 * (p.ν * M ^ p.γ)) :=
    resolverGrad_abs_le_of_abs_ball
      (p := p) (w := wPos) (M := M) hM hwPos_cont hwPos_ball y
  have hq_abs : |q| ≤ 1 := by
    have hq_nonneg : 0 ≤ q := by
      exact Real.rpow_nonneg hbase_pos.le _
    have hq_le : q ≤ 1 := by
      dsimp [q]
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase_one (by linarith [p.hβ])
    rw [abs_of_nonneg hq_nonneg]
    exact hq_le
  have hqDen_abs : |qDen| ≤ 1 := by
    have hqDen_nonneg : 0 ≤ qDen := by
      exact Real.rpow_nonneg hbase_pos.le _
    have hqDen_le : qDen ≤ 1 := by
      dsimp [qDen]
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase_one (by linarith [p.hβ])
    rw [abs_of_nonneg hqDen_nonneg]
    exact hqDen_le
  by_cases hpos : 0 < intervalDomainLift w y
  · obtain ⟨dpos, gp, hderiv, hdpos, hgp_eq⟩ :=
      truncatedChemFluxLifted_deriv_product_rule_of_abs_ball
        (p := p) (w := w) (M := M) hM hw_cont hball y hdiff
    refine ⟨dpos, gp, q, qDen, ?_, hdpos, ?_, ?_, hq_abs, hqDen_abs⟩
    · simpa [q, qDen, wPos] using hderiv
    · simpa [wPos] using hgrad_bound
    · rw [hgp_eq]
      have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
        intervalDomainLift_pos_mem_Ioo_of_differentiableAt hpos (hdiff hpos)
      simpa [wPos] using resolverGrad_deriv_abs_le_of_abs_ball
        (p := p) (w := wPos) (M := M) hM hwPos_cont hwPos_ball hyIoo
  · have hy_nonpos : intervalDomainLift w y ≤ 0 := le_of_not_gt hpos
    have hpp_zero : positivePart (intervalDomainLift w y) = 0 :=
      positivePart_eq_zero_of_nonpos hy_nonpos
    have hflux_zero :
        deriv (truncatedChemFluxLifted p w) y = 0 :=
      truncatedChemFluxLifted_deriv_zero_of_lift_nonpos_of_abs_ball
        (p := p) (w := w) (M := M) hM hw_cont hball hy_nonpos
    have hMpow_nonneg : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM.le _
    have hsrc_nonneg : 0 ≤ p.ν * M ^ p.γ :=
      mul_nonneg p.hν.le hMpow_nonneg
    have hvalue_nonneg :
        0 ≤ Real.sqrt (∑' k : ℕ,
          (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
          * (2 * (p.ν * M ^ p.γ)) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) hsrc_nonneg)
    have hgp_bound :
        |(0 : ℝ)| ≤
          p.μ * (Real.sqrt (∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
              * (2 * (p.ν * M ^ p.γ)))
            + p.ν * M ^ p.γ :=
      by
        rw [abs_zero]
        exact add_nonneg (mul_nonneg p.hμ.le hvalue_nonneg) hsrc_nonneg
    refine ⟨0, 0, q, qDen, ?_, ?_, ?_, hgp_bound, hq_abs, hqDen_abs⟩
    · simp [hflux_zero, hpp_zero]
    · simp
    · simpa [wPos] using hgrad_bound
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedChemFluxLifted_deriv_abs_le_of_abs_ball_grad_prime
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M G : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    (hgrad : ∀ x : ℝ, |deriv (intervalDomainLift w) x| ≤ G)
    (y : ℝ)
    (hdiff : 0 < intervalDomainLift w y →
      DifferentiableAt ℝ (intervalDomainLift w) y) :
    |deriv (truncatedChemFluxLifted p w) y| ≤
      (M *
          (p.μ * (Real.sqrt (∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
              * (2 * (p.ν * M ^ p.γ))) + p.ν * M ^ p.γ)
        + p.β * M *
          (Real.sqrt (∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2)
              * (2 * (p.ν * M ^ p.γ))) ^ 2)
        + (Real.sqrt (∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2)
              * (2 * (p.ν * M ^ p.γ))) * G := by
  let Γ : ℝ := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2)
        * (2 * (p.ν * M ^ p.γ))
  let V : ℝ := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
        * (2 * (p.ν * M ^ p.γ))
  let H : ℝ := p.μ * V + p.ν * M ^ p.γ
  obtain ⟨dpos, gp, q, qDen, hderiv, hdpos, hgradR, hgp, hq, hqDen⟩ :=
    truncatedChemFluxLifted_deriv_terms_of_abs_ball
      p hM hw_cont hball y hdiff
  simpa [Γ, V, H] using
    (truncatedChemFluxLifted_deriv_abs_le_of_ball_grad
      (p := p) (w := w) (M := M) (Γ := Γ) (H := H) (G := G)
      (Q := 1) (QDen := 1) hM hball hgrad y hderiv hdpos
      (by simpa [Γ] using hgradR) (by simpa [H, V] using hgp)
      hq hqDen)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedChemFluxLifted_continuousOn_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M) :
    ContinuousOn (truncatedChemFluxLifted p w) (Set.Icc (0 : ℝ) 1) := by
  have _ := hM
  have _ := hball
  classical
  let wPos : intervalDomainPoint → ℝ := fun x => positivePart (w x)
  have hwPos_cont : Continuous wPos := by
    simpa [wPos] using positivePart_slice_continuous hw_cont
  have hUcont : ContinuousOn (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) :=
    _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_a2e902fb7e hw_cont
  have hUPoscont : ContinuousOn (intervalDomainLift wPos) (Set.Icc (0 : ℝ) 1) :=
    _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_a2e902fb7e hwPos_cont
  have hpos_cont : Continuous fun r : ℝ => positivePart r := by
    simpa [positivePart] using (continuous_id.max continuous_const)
  have hpp_cont :
      ContinuousOn (fun y : ℝ => positivePart (intervalDomainLift w y))
        (Set.Icc (0 : ℝ) 1) :=
    hpos_cont.continuousOn.comp hUcont (fun _ _ => Set.mem_univ _)
  have hgrad_cont :
      ContinuousOn (fun y : ℝ => resolverGradReal p wPos y)
        (Set.Icc (0 : ℝ) 1) :=
    (resolverGradReal_continuous_of_continuousOn p hUPoscont).continuousOn
  have hR_cont :
      ContinuousOn
        (intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos))
        (Set.Icc (0 : ℝ) 1) := by
    have hseries_cont : Continuous (fun y : ℝ =>
        ∑' k : ℕ, (Chemotaxis.PDE.intervalNeumannResolverCoeff p wPos k).re *
          unitIntervalCosineMode k y) :=
      Chemotaxis.IntervalDuhamelIntegrability.resolverValueReal_continuous_of_continuousOn
        p hUPoscont
    refine hseries_cont.continuousOn.congr ?_
    intro y hy
    simp [intervalDomainLift, hy, Chemotaxis.PDE.intervalNeumannResolverR]
  have hbase_cont :
      ContinuousOn
        (fun y : ℝ =>
          1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y)
        (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add hR_cont
  have hden_cont :
      ContinuousOn
        (fun y : ℝ =>
          (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y) ^
            p.β)
        (Set.Icc (0 : ℝ) 1) :=
    hbase_cont.rpow_const (fun _ _ => Or.inr p.hβ)
  have hden_ne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y) ^
          p.β ≠ 0 := by
    intro y _hy
    have hbase_pos :
        0 < 1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) y := by
      simpa [wPos] using
      resolverR_lift_one_add_pos_of_abs_ball
        (p := p) (w := w) hw_cont y
    exact ne_of_gt (Real.rpow_pos_of_pos hbase_pos p.β)
  exact (hpp_cont.mul hgrad_cont).div hden_cont hden_ne
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn) in
 theorem truncatedChemFluxLifted_hasDerivAt_off_transversal_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    (hdiff : ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (intervalDomainLift w) y) :
    ∀ y ∈ Ioo (0 : ℝ) 1 \
        picardTransversalZeroSet (intervalDomainLift w),
      HasDerivAt (truncatedChemFluxLifted p w)
        (deriv (truncatedChemFluxLifted p w) y) y := by
  classical
  intro y hy
  have hyIoo : y ∈ Ioo (0 : ℝ) 1 := hy.1
  have hy_not_bad :
      intervalDomainLift w y = 0 → deriv (intervalDomainLift w) y = 0 := by
    intro hzero
    by_contra hne
    exact hy.2 ⟨hyIoo, hzero, hne⟩
  have hw_has : HasDerivAt (intervalDomainLift w)
      (deriv (intervalDomainLift w) y) y :=
    (hdiff y hyIoo).hasDerivAt
  let wPos : intervalDomainPoint → ℝ := fun x => positivePart (w x)
  have hwPos_cont : Continuous wPos := by
    simpa [wPos] using positivePart_slice_continuous hw_cont
  have hwPos_ball : ∀ x : intervalDomainPoint, |wPos x| ≤ M := by
    simpa [wPos] using positivePart_slice_abs_le_of_abs_ball hball
  let R : ℝ → ℝ :=
    fun z => intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p wPos) z
  let g : ℝ → ℝ := fun z => resolverGradReal p wPos z
  let a : ℝ → ℝ := fun z => positivePart (intervalDomainLift w z)
  let q : ℝ → ℝ := fun z => (1 + R z) ^ (-p.β)
  have hflux_eq : truncatedChemFluxLifted p w =
      fun z => a z * g z * q z := by
    funext z
    have hbase_nonneg : 0 ≤ 1 + R z := by
      simpa [R] using resolverR_lift_one_add_nonneg_of_abs_ball
        (p := p) (w := w) hw_cont z
    unfold truncatedChemFluxLifted
    rw [div_eq_mul_inv, ← Real.rpow_neg hbase_nonneg]
  obtain ⟨dpos, ha_has⟩ :=
    positivePart_comp_hasDerivAt_of_hasDerivAt_not_bad hw_has hy_not_bad
  obtain ⟨_src, hg_raw, _hsrc⟩ :=
    resolverGradReal_hasDerivAt_signed_ellipticBound_of_abs_ball
      (p := p) (w := wPos) (M := M) hM hwPos_cont hwPos_ball hyIoo
  have hg_has : HasDerivAt g (deriv g y) y := by
    simpa [g, hg_raw.deriv] using hg_raw
  have hUcont : ContinuousOn (intervalDomainLift wPos) (Icc (0 : ℝ) 1) :=
    _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_a2e902fb7e hwPos_cont
  have hR_has : HasDerivAt R (g y) y := by
    simpa [R, g] using
      intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
        (p := p) (u := wPos) hUcont hyIoo
  have hbase_has : HasDerivAt (fun z : ℝ => 1 + R z) (g y) y :=
    hR_has.const_add 1
  have hbase_pos : 0 < 1 + R y := by
    simpa [R] using resolverR_lift_one_add_pos_of_abs_ball
      (p := p) (w := w) hw_cont y
  have hq_has :
      HasDerivAt q (g y * (-p.β) * (1 + R y) ^ (-p.β - 1)) y := by
    simpa [q, sub_eq_add_neg] using
      hbase_has.rpow_const (p := -p.β) (Or.inl (ne_of_gt hbase_pos))
  have hag_has : HasDerivAt (fun z : ℝ => a z * g z)
      (dpos * g y + a y * deriv g y) y := by
    exact ha_has.mul hg_has
  have hprod_has : HasDerivAt (fun z : ℝ => a z * g z * q z)
      ((dpos * g y + a y * deriv g y) * q y
        + (a y * g y) * (g y * (-p.β) * (1 + R y) ^ (-p.β - 1))) y := by
    exact hag_has.mul hq_has
  have hflux_has : HasDerivAt (truncatedChemFluxLifted p w)
      ((dpos * g y + a y * deriv g y) * q y
        + (a y * g y) * (g y * (-p.β) * (1 + R y) ^ (-p.β - 1))) y := by
    rw [hflux_eq]
    exact hprod_has
  rw [hflux_has.deriv]
  exact hflux_has
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedChemFluxLifted_ibpRegularity_of_abs_ball
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {M C : ℝ}
    (hM : 0 < M) (hw_cont : Continuous w)
    (hball : ∀ x : intervalDomainPoint, |w x| ≤ M)
    (hdiff : ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (intervalDomainLift w) y)
    (hderiv_bound : ∀ y ∈ Icc (0 : ℝ) 1,
      |deriv (truncatedChemFluxLifted p w) y| ≤ C) :
    Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
      (truncatedChemFluxLifted p w) := by
  let bad := picardTransversalZeroSet (intervalDomainLift w)
  refine ⟨bad, ?_, ?_, ?_, ?_⟩
  · simpa [bad] using
      picardTransversalZeroSet_countable_of_differentiableAt hdiff
  · exact truncatedChemFluxLifted_continuousOn_of_abs_ball
      p hM hw_cont hball
  · simpa [bad] using
      truncatedChemFluxLifted_hasDerivAt_off_transversal_of_abs_ball
        p hM hw_cont hball hdiff
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num : (0 : ℝ) ≤ 1)]
    refine Integrable.mono' (integrable_const C)
      ((measurable_deriv _).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs]
    exact hderiv_bound y ⟨hy.1.le, hy.2⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedWindowedSource_measurable_of_abs_ball
    (p : CM2Params)
    {w : ℝ → intervalDomainPoint → ℝ}
    {Src : ℕ → ℝ → ℝ → ℝ} {n : ℕ} {a hi M : ℝ}
    (hM : 0 < M)
    (hw_joint : Measurable (fun q : ℝ × ℝ =>
      intervalDomainLift (w q.1) q.2))
    (hw_cont : ∀ s, a ≤ s → s ≤ hi → Continuous (w s))
    (hball : ∀ s, a ≤ s → s ≤ hi →
      ∀ x : intervalDomainPoint, |w s x| ≤ M)
    (hdiff : ∀ s, a ≤ s → s ≤ hi → ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (intervalDomainLift (w s)) y)
    (hSrc : ∀ s y,
      Src n s y = truncatedLogisticLifted p (w s) y
        - p.χ₀ * deriv (truncatedChemFluxLifted p (w s)) y) :
    Measurable (Function.uncurry (truncatedWindowedSource Src n a hi)) := by
  apply truncatedWindowedSource_measurable_of_truncated_formula hw_joint
  · intro s has hshi y hyIoo hpos
    apply truncatedChemFluxLifted_hasDerivAt_off_transversal_of_abs_ball
      p hM (hw_cont s has hshi) (hball s has hshi)
      (hdiff s has hshi) y
    exact ⟨hyIoo, fun hybad => (ne_of_gt hpos) hybad.2.1⟩
  · intro s has hshi y _hyIoo hnonpos
    exact truncatedChemFluxLifted_deriv_zero_of_lift_nonpos_of_abs_ball
      p hM (hw_cont s has hshi) (hball s has hshi) hnonpos
  · exact hSrc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On a whole terminal positive-time window, the lifted truncated
Picard-limit slices share one Lipschitz constant on `[0,1]`.  The proof starts
from the near-zero left profile and chains finitely many equal-width
contracting restart windows up to `t`; the last chained window is retained in
the conclusion instead of being evaluated only at its right endpoint. -/
theorem truncatedPicardLimit_lipschitzOn_positive_window
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ DT.T) :
    ∃ lo G : ℝ, 0 < lo ∧ lo < t ∧ 0 ≤ G ∧
      ∀ s, lo ≤ s → s ≤ t →
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
          |intervalDomainLift
            ((truncatedConjugatePicardLimit p u₀ DT.T) s) x -
           intervalDomainLift
            ((truncatedConjugatePicardLimit p u₀ DT.T) s) y| ≤ G * |x - y| := by
  have hmeas_iterates_grad : ∀ k,
      HasJointMeasurability (truncatedConjugatePicardIter p u₀ k) := by
    intro k
    induction k with
    | zero => exact DT.hbase_meas
    | succ k ih => exact DT.hmeas_preserved _ ih
  let U : ℕ → ℝ → intervalDomainPoint → ℝ :=
    fun n s => truncatedConjugatePicardIter p u₀ n s
  let Src : ℕ → ℝ → ℝ → ℝ :=
    fun n s y =>
      truncatedLogisticLifted p (U n s) y
        - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y
  let Mw : ℝ := DT.M
  let A_L : ℝ := DT.M * (p.a + p.b * DT.M ^ p.α)
  let Γ_M : ℝ := Real.sqrt (∑' k : ℕ,
    (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2)
      * (2 * (p.ν * DT.M ^ p.γ))
  let V_M : ℝ := Real.sqrt (∑' k : ℕ,
    (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2)
      * (2 * (p.ν * DT.M ^ p.γ))
  let H_M : ℝ := p.μ * V_M + p.ν * DT.M ^ p.γ
  let A_F : ℝ := DT.M * H_M + p.β * DT.M * Γ_M ^ 2
  let B_F : ℝ := Γ_M
  have hΓ_M_nn : 0 ≤ Γ_M := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) (mul_nonneg (le_of_lt p.hν)
      (Real.rpow_nonneg (le_of_lt DT.hM) _)))
  have hV_M_nn : 0 ≤ V_M := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) (mul_nonneg (le_of_lt p.hν)
      (Real.rpow_nonneg (le_of_lt DT.hM) _)))
  have hH_M_nn : 0 ≤ H_M := by
    dsimp only [H_M]
    exact add_nonneg (mul_nonneg p.hμ.le hV_M_nn)
      (mul_nonneg p.hν.le (Real.rpow_nonneg DT.hM.le _))
  have hBF_nn : 0 ≤ B_F := by
    simpa [B_F] using hΓ_M_nn
  have hAL_nn : 0 ≤ A_L := mul_nonneg (le_of_lt DT.hM) (add_nonneg p.ha
    (mul_nonneg p.hb (Real.rpow_nonneg (le_of_lt DT.hM) _)))
  have hAF_nn : 0 ≤ A_F := by
    dsimp only [A_F]
    exact add_nonneg (mul_nonneg DT.hM.le hH_M_nn)
      (mul_nonneg (mul_nonneg p.hβ DT.hM.le) (sq_nonneg _))
  let C : EqualStepGradientWindowChain t B_F p.χ₀ :=
    Classical.choice (exists_equalStepGradientWindowChain ht hBF_nn)
  let a : ℝ := C.a 0
  let lo : ℝ := C.lo 0
  let hi : ℝ := C.hi 0
  have ha : 0 < a := by
    dsimp only [a]
    exact C.a_pos 0
  have hlo_pos : 0 < lo := by
    exact ha.trans (by
      dsimp only [a, lo]
      exact C.a_lt_lo 0)
  have hlo_t : lo ≤ t := by
    dsimp only [lo]
    exact (C.lo_le_hi 0).trans (C.hi_le_target (Nat.zero_le C.N))
  have hloT : lo ≤ DT.T := hlo_t.trans htT
  have hBcontr : truncWindowB B_F p.χ₀ a hi < 1 := by
    dsimp only [a, hi]
    exact C.window_contraction 0
  let Gw : ℝ := truncWindowFixedG Mw A_L A_F B_F p.χ₀ a lo hi
  have hGw_nn : 0 ≤ Gw := by
    dsimp only [Gw]
    simp only [truncWindowFixedG, truncWindowA]
    apply div_nonneg
    · apply add_nonneg
      · exact mul_nonneg
          (div_nonneg
            Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
            (Real.sqrt_nonneg _)) (le_of_lt DT.hM)
      · exact mul_nonneg
          (mul_nonneg
            Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
            (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
          (add_nonneg hAL_nn (mul_nonneg (abs_nonneg _) hAF_nn))
    · linarith
  have hleft_zero : ∀ n : ℕ, IterGradOnWindow U a lo n Gw := by
    have hM : 0 ≤ Mw := le_of_lt DT.hM
    have hPaG : truncLeftProfile Mw A_L A_F B_F p.χ₀ lo a ≤ Gw := by
      dsimp only [Gw]
      exact truncLeftProfile_le_Gw hM hAL_nn hAF_nn hBF_nn ha
        (by
          dsimp only [lo, a]
          rw [C.lo_zero, C.a_zero])
        (by
          dsimp only [hi, a]
          rw [C.hi_zero, C.a_zero])
        hBcontr
    have hleftContr : truncLeftB B_F p.χ₀ lo < 1 := by
      have hlo_span : lo ≤ hi - a := by
        dsimp only [lo, hi, a]
        rw [C.lo_zero, C.hi_sub_a]
        nlinarith [C.h_pos]
      have hsqrt_le : Real.sqrt lo ≤ Real.sqrt (hi - a) :=
        Real.sqrt_le_sqrt hlo_span
      have htwo_sqrt_le :
          2 * Real.sqrt lo ≤ 2 * Real.sqrt (hi - a) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      have hK_nonneg :
          0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
      have hchiBF_nonneg : 0 ≤ |p.χ₀| * B_F :=
        mul_nonneg (abs_nonneg p.χ₀) hBF_nn
      have hb_core :
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * (2 * Real.sqrt lo)
            ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * (2 * Real.sqrt (hi - a)) :=
        mul_le_mul_of_nonneg_left htwo_sqrt_le hK_nonneg
      have hb_le : truncLeftB B_F p.χ₀ lo ≤ truncWindowB B_F p.χ₀ a hi := by
        rw [truncLeftB, truncWindowB, truncLeftBeta]
        calc
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                * (2 * Real.sqrt lo) * (|p.χ₀| * B_F)
              ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                * (2 * Real.sqrt (hi - a)) * (|p.χ₀| * B_F) :=
                mul_le_mul_of_nonneg_right hb_core hchiBF_nonneg
          _ = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                * (2 * Real.sqrt (hi - a)) * |p.χ₀| * B_F := by ring
      exact lt_of_le_of_lt hb_le hBcontr
    have base : IterGradLeftProfile U Mw A_L A_F B_F p.χ₀ lo 0 := by
      simpa [Mw] using
        truncatedConjugatePicardIter_zero_left_profile
          (p := p) (u₀ := u₀) DT U (by intro n s; rfl)
          hAL_nn hAF_nn hBF_nn hlo_pos hleftContr
    have source : ∀ n, IterGradLeftProfile U Mw A_L A_F B_F p.χ₀ lo n →
        ∀ s, 0 < s → s ≤ lo → ∀ y,
          |Src n s y| ≤ truncLeftSourceConst A_L A_F p.χ₀ +
            truncLeftBeta B_F p.χ₀ *
              truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s := by
      intro n hprofile s hs_pos hs_lo y
      have hball_cont := truncatedConjugatePicardIter_ball p u₀
        DT.hbase_ball DT.hbase_cont DT.hmapsTo DT.hcont_preserved
        DT.hbase_meas DT.hmeas_preserved n
      have hs_T : s ≤ DT.T := hs_lo.trans hloT
      have hball : ∀ x, |U n s x| ≤ DT.M := hball_cont.1 s hs_pos hs_T
      have hK_nonneg :
          0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
      have hprofile_nonneg :
          0 ≤ truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s := by
        unfold truncLeftProfile truncLeftSingularC
        exact add_nonneg
          (div_nonneg (mul_nonneg hK_nonneg hM) (Real.sqrt_nonneg _))
          (truncLeftD_nonneg hM hAL_nn hAF_nn hBF_nn hlo_pos.le hleftContr)
      dsimp only [Src]
      have hlog : |truncatedLogisticLifted p (U n s) y| ≤ A_L := by
        have hlift_bound : |intervalDomainLift (U n s) y| ≤ DT.M := by
          by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
          · simp only [intervalDomainLift, dif_pos hy]
            exact hball ⟨y, hy⟩
          · simp only [intervalDomainLift, dif_neg hy, abs_zero]
            exact le_of_lt DT.hM
        change |truncatedLogisticLocal p (intervalDomainLift (U n s) y)| ≤ _
        exact truncatedLogisticLocal_abs_le_of_abs_le_prime p DT.hM hlift_bound
      have hflux :
          |deriv (truncatedChemFluxLifted p (U n s)) y| ≤
            A_F + B_F * truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s := by
        by_cases hyIoo : y ∈ Set.Ioo (0 : ℝ) 1
        · have hdiff_pos :
              0 < intervalDomainLift (U n s) y →
                DifferentiableAt ℝ (intervalDomainLift (U n s)) y := by
            intro _hy_pos
            exact (hprofile s hs_pos hs_lo).2 y hyIoo
          have hb :=
            truncatedChemFluxLifted_deriv_abs_le_of_abs_ball_grad_prime
              (p := p) (w := U n s) (M := DT.M)
              (G := truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s)
              DT.hM (hball_cont.2 s hs_pos hs_T) hball
              (hprofile s hs_pos hs_lo).1 y hdiff_pos
          convert hb using 1
        · have hflux_zero :
              deriv (truncatedChemFluxLifted p (U n s)) y = 0 :=
            truncatedChemFluxLifted_deriv_eq_zero_off_Ioo
              (p := p) (w := U n s) hyIoo
          rw [hflux_zero, abs_zero]
          exact add_nonneg hAF_nn (mul_nonneg hBF_nn hprofile_nonneg)
      calc
        |truncatedLogisticLifted p (U n s) y
            - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y|
            ≤ |truncatedLogisticLifted p (U n s) y|
              + |p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y| := by
                simpa using
                  (abs_sub_le (truncatedLogisticLifted p (U n s) y) 0
                    (p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y))
        _ = |truncatedLogisticLifted p (U n s) y|
              + |p.χ₀| * |deriv (truncatedChemFluxLifted p (U n s)) y| := by
            rw [abs_mul]
        _ ≤ A_L + |p.χ₀| *
              (A_F + B_F * truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s) := by
            exact add_le_add hlog
              (mul_le_mul_of_nonneg_left hflux (abs_nonneg p.χ₀))
        _ = truncLeftSourceConst A_L A_F p.χ₀
              + truncLeftBeta B_F p.χ₀ *
                truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s := by
            simp [truncLeftSourceConst, truncLeftBeta]
            ring
    have kernel : ∀ n,
        IterGradLeftProfile U Mw A_L A_F B_F p.χ₀ lo n →
        (∀ s, 0 < s → s ≤ lo → ∀ y,
          |Src n s y| ≤ truncLeftSourceConst A_L A_F p.χ₀ +
            truncLeftBeta B_F p.χ₀ *
              truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s) →
        IterGradLeftProfile U Mw A_L A_F B_F p.χ₀ lo (n + 1) := by
      intro n hprev hsrc
      have hball_cont_n := truncatedConjugatePicardIter_ball p u₀
        DT.hbase_ball DT.hbase_cont DT.hmapsTo DT.hcont_preserved
        DT.hbase_meas DT.hmeas_preserved n
      have hU_joint : Measurable (fun q : ℝ × ℝ =>
          intervalDomainLift (U n q.1) q.2) := by
        simpa [U, HasJointMeasurability] using hmeas_iterates_grad n
      have hsource_meas : ∀ (a' τ' : ℝ), 0 < a' → a' < τ' → τ' ≤ lo →
          Measurable (Function.uncurry (truncatedWindowedSource Src n a' τ')) := by
        intro a' τ' ha' _haτ hτ'lo
        apply truncatedWindowedSource_measurable_of_abs_ball
          (p := p) (w := fun s => U n s) (M := DT.M)
          DT.hM hU_joint
        · intro s has hsτ
          have hspos : 0 < s := ha'.trans_le has
          have hslo : s ≤ lo := hsτ.trans hτ'lo
          exact hball_cont_n.2 s hspos (hslo.trans hloT)
        · intro s has hsτ x
          have hspos : 0 < s := ha'.trans_le has
          have hslo : s ≤ lo := hsτ.trans hτ'lo
          exact hball_cont_n.1 s hspos (hslo.trans hloT) x
        · intro s has hsτ y hyIoo
          exact (hprev s (ha'.trans_le has) (hsτ.trans hτ'lo)).2 y hyIoo
        · intro s y
          rfl
      have hflux_reg : ∀ s, 0 < s → s ≤ lo →
          Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
            (truncatedChemFluxLifted p (U n s)) := by
        intro s hspos hslo
        have hsT : s ≤ DT.T := hslo.trans hloT
        have hw_cont := hball_cont_n.2 s hspos hsT
        have hball := hball_cont_n.1 s hspos hsT
        have hgrad_s := hprev s hspos hslo
        have hprofile_nonneg :
            0 ≤ truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s :=
          (abs_nonneg (deriv (intervalDomainLift (U n s)) 0)).trans
            (hgrad_s.1 0)
        have hC_nonneg :
            0 ≤ A_F + B_F * truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s :=
          add_nonneg hAF_nn (mul_nonneg hBF_nn hprofile_nonneg)
        have hderiv_bound : ∀ y ∈ Icc (0 : ℝ) 1,
            |deriv (truncatedChemFluxLifted p (U n s)) y| ≤
              A_F + B_F * truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s := by
          intro y _hy
          by_cases hyIoo : y ∈ Ioo (0 : ℝ) 1
          · have hdiff_pos :
                0 < intervalDomainLift (U n s) y →
                  DifferentiableAt ℝ (intervalDomainLift (U n s)) y :=
              fun _ => hgrad_s.2 y hyIoo
            have hb :=
              truncatedChemFluxLifted_deriv_abs_le_of_abs_ball_grad_prime
                (p := p) (w := U n s) (M := DT.M)
                (G := truncLeftProfile Mw A_L A_F B_F p.χ₀ lo s)
                DT.hM hw_cont hball hgrad_s.1 y hdiff_pos
            convert hb using 1
          · rw [truncatedChemFluxLifted_deriv_eq_zero_off_Ioo
                (p := p) (w := U n s) hyIoo, abs_zero]
            exact hC_nonneg
        exact truncatedChemFluxLifted_ibpRegularity_of_abs_ball
          p DT.hM hw_cont hball hgrad_s.2 hderiv_bound
      simpa [Mw] using
        ((truncatedConjugatePicardIter_succ_left_profile
          (p := p) (u₀ := u₀) DT U (by intro n s; rfl) Src
          (by intro n s y; rfl)
          hAL_nn hAF_nn hBF_nn hlo_pos hloT hleftContr)
          n hsource_meas hflux_reg hsrc)
    exact IterGradOnWindow.of_left_profile hM ha
      (truncLeftProfile_all_of_hypotheses ⟨base, source, kernel⟩) hPaG
  have hbuild : ∀ k, k ≤ C.N →
      (∀ n : ℕ, IterGradOnWindow U (C.a k) (C.lo k) n Gw) →
        TruncatedGradientWindowImplication
          p U Src Mw A_L A_F B_F (C.a k) (C.lo k) (C.hi k) Gw := by
    intro k hk hleft_k
    have hak_pos : 0 < C.a k := C.a_pos k
    have haklo : C.a k < C.lo k := C.a_lt_lo k
    have hlokhi : C.lo k ≤ C.hi k := C.lo_le_hi k
    have hhikT : C.hi k ≤ DT.T := (C.hi_le_target hk).trans htT
    have hBcontr_k : truncWindowB B_F p.χ₀ (C.a k) (C.hi k) < 1 :=
      C.window_contraction k
    exact
      { hM_nonneg := le_of_lt DT.hM
        hAL_nonneg := hAL_nn
        hAF_nonneg := hAF_nn
        hBF_nonneg := hBF_nn
        hG_nonneg := hGw_nn
        ha_lt_lo := haklo
        hlo_le_hi := hlokhi
        hclosed := by
          rw [C.affine_eq_zero k]
          dsimp only [Gw]
          exact affine_fixed_closes hBcontr
        hleft := hleft_k
        hbase := by
          have hraw := truncatedConjugatePicardIter_zero_window_gradient
            (p := p) (u₀ := u₀) DT U (by intro n s; rfl)
            hAL_nn hAF_nn hBF_nn hak_pos haklo hlokhi hhikT hBcontr_k
          rw [C.fixedG_eq_zero k] at hraw
          simpa only [Mw, Gw, a, lo, hi] using hraw
        hsource_of_grad := by
          intro n hgrad s ha_s hs_hi y
          have hball_cont := truncatedConjugatePicardIter_ball p u₀
            DT.hbase_ball DT.hbase_cont DT.hmapsTo DT.hcont_preserved
            DT.hbase_meas DT.hmeas_preserved n
          have hs_pos : 0 < s := hak_pos.trans_le ha_s
          have hs_T : s ≤ DT.T := hs_hi.trans hhikT
          have hball : ∀ x, |U n s x| ≤ DT.M :=
            hball_cont.1 s hs_pos hs_T
          apply abs_logistic_sub_chi_flux_le
          · have hlift_bound : |intervalDomainLift (U n s) y| ≤ DT.M := by
              by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
              · simp only [intervalDomainLift, dif_pos hy]
                exact hball ⟨y, hy⟩
              · simp only [intervalDomainLift, dif_neg hy, abs_zero]
                exact le_of_lt DT.hM
            change |truncatedLogisticLifted p (U n s) y| ≤ A_L
            change |truncatedLogisticLocal p (intervalDomainLift (U n s) y)| ≤ _
            exact truncatedLogisticLocal_abs_le_of_abs_le_prime p DT.hM hlift_bound
          · by_cases hyIoo : y ∈ Set.Ioo (0 : ℝ) 1
            · have hgrad_s := hgrad s ha_s hs_hi
              have hdiff_pos :
                  0 < intervalDomainLift (U n s) y →
                    DifferentiableAt ℝ (intervalDomainLift (U n s)) y :=
                fun _ => hgrad_s.2 y hyIoo
              have hb :=
                truncatedChemFluxLifted_deriv_abs_le_of_abs_ball_grad_prime
                  (p := p) (w := U n s) (M := DT.M) (G := Gw)
                  DT.hM (hball_cont.2 s hs_pos hs_T) hball
                  hgrad_s.1 y hdiff_pos
              convert hb using 1
            · rw [truncatedChemFluxLifted_deriv_eq_zero_off_Ioo
                  (p := p) (w := U n s) hyIoo, abs_zero]
              exact add_nonneg hAF_nn (mul_nonneg hBF_nn hGw_nn)
        hkernel_step := by
          intro n hprev hsrc
          have hball_cont_n := truncatedConjugatePicardIter_ball p u₀
            DT.hbase_ball DT.hbase_cont DT.hmapsTo DT.hcont_preserved
            DT.hbase_meas DT.hmeas_preserved n
          have hU_joint : Measurable (fun q : ℝ × ℝ =>
              intervalDomainLift (U n q.1) q.2) := by
            simpa [U, HasJointMeasurability] using hmeas_iterates_grad n
          have hsource_meas : ∀ τ' : ℝ,
              0 < C.a k → C.a k < τ' → τ' ≤ C.hi k →
                Measurable (Function.uncurry
                  (truncatedWindowedSource Src n (C.a k) τ')) := by
            intro τ' ha' _haτ hτ'hi
            apply truncatedWindowedSource_measurable_of_abs_ball
              (p := p) (w := fun s => U n s) (M := DT.M)
              DT.hM hU_joint
            · intro s has hsτ
              have hspos : 0 < s := ha'.trans_le has
              have hshi : s ≤ C.hi k := hsτ.trans hτ'hi
              exact hball_cont_n.2 s hspos (hshi.trans hhikT)
            · intro s has hsτ x
              have hspos : 0 < s := ha'.trans_le has
              have hshi : s ≤ C.hi k := hsτ.trans hτ'hi
              exact hball_cont_n.1 s hspos (hshi.trans hhikT) x
            · intro s has hsτ y hyIoo
              exact (hprev s has (hsτ.trans hτ'hi)).2 y hyIoo
            · intro s y
              rfl
          have hflux_reg : ∀ s, C.a k ≤ s → s ≤ C.hi k →
              Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
                (truncatedChemFluxLifted p (U n s)) := by
            intro s has hshi
            have hspos : 0 < s := hak_pos.trans_le has
            have hsT : s ≤ DT.T := hshi.trans hhikT
            have hw_cont := hball_cont_n.2 s hspos hsT
            have hball := hball_cont_n.1 s hspos hsT
            have hgrad_s := hprev s has hshi
            have hC_nonneg : 0 ≤ A_F + B_F * Gw :=
              add_nonneg hAF_nn (mul_nonneg hBF_nn hGw_nn)
            have hderiv_bound : ∀ y ∈ Icc (0 : ℝ) 1,
                |deriv (truncatedChemFluxLifted p (U n s)) y| ≤
                  A_F + B_F * Gw := by
              intro y _hy
              by_cases hyIoo : y ∈ Ioo (0 : ℝ) 1
              · have hdiff_pos :
                    0 < intervalDomainLift (U n s) y →
                      DifferentiableAt ℝ (intervalDomainLift (U n s)) y :=
                  fun _ => hgrad_s.2 y hyIoo
                have hb :=
                  truncatedChemFluxLifted_deriv_abs_le_of_abs_ball_grad_prime
                    (p := p) (w := U n s) (M := DT.M) (G := Gw)
                    DT.hM hw_cont hball hgrad_s.1 y hdiff_pos
                convert hb using 1
              · rw [truncatedChemFluxLifted_deriv_eq_zero_off_Ioo
                    (p := p) (w := U n s) hyIoo, abs_zero]
                exact hC_nonneg
            exact truncatedChemFluxLifted_ibpRegularity_of_abs_ball
              p DT.hM hw_cont hball hgrad_s.2 hderiv_bound
          dsimp only [Mw]
          exact (truncatedConjugatePicardIter_succ_window_gradient
            (p := p) (u₀ := u₀) DT U (by intro n s; rfl) Src
            (by intro n s y; rfl)
            hAL_nn hAF_nn hBF_nn hGw_nn hak_pos haklo hlokhi hhikT)
            n hsource_meas hflux_reg hsrc }
  have hall : ∀ k, k ≤ C.N → ∀ n : ℕ,
      IterGradOnWindow U (C.lo k) (C.hi k) n Gw :=
    truncatedGradientWindow_chain_all
      (p := p) (U := U) (Src := Src)
      (M := Mw) (A_L := A_L) (A_F := A_F) (B_F := B_F) (G := Gw)
      (N := C.N) (a := fun k => C.a k) (lo := fun k => C.lo k)
      (hi := fun k => C.hi k)
      (fun k _ => C.next_a k) (fun k _ => C.overlap k)
      (by simpa [a, lo] using hleft_zero) hbuild
  have hlast : ∀ n : ℕ,
      IterGradOnWindow
        (fun n s => truncatedConjugatePicardIter p u₀ n s)
        (C.lo C.N) (C.hi C.N) n Gw := by
    simpa [U] using hall C.N le_rfl
  have hlast_lo_pos : 0 < C.lo C.N :=
    (C.a_pos C.N).trans (C.a_lt_lo C.N)
  have hlast_lo_t : C.lo C.N < t := by
    calc
      C.lo C.N < ((C.N : ℝ) + 4) * C.h := by
        dsimp [EqualStepGradientWindowChain.lo]
        nlinarith [C.h_pos]
      _ = t := C.target
  refine ⟨C.lo C.N, Gw, hlast_lo_pos, hlast_lo_t, hGw_nn, ?_⟩
  intro s hlos hst x hx y hy
  exact truncatedPicardLimit_lipschitzOn_of_window_grad
    DT (hlast_lo_pos.trans_le hlos) (hst.trans htT) hlos
      (by simpa [C.hi_last] using hst) hGw_nn hlast x hx y hy
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At every positive time, the lifted truncated Picard-limit slice is
Lipschitz on `[0,1]`. -/
theorem truncatedPicardLimit_lipschitzOn_positive_time
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ DT.T) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |intervalDomainLift
        ((truncatedConjugatePicardLimit p u₀ DT.T) t) x -
       intervalDomainLift
        ((truncatedConjugatePicardLimit p u₀ DT.T) t) y| ≤ G * |x - y| := by
  obtain ⟨lo, G, _hlo, hlot, hG, hwindow⟩ :=
    truncatedPicardLimit_lipschitzOn_positive_window DT ht htT
  exact ⟨G, hG, hwindow t hlot.le le_rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem truncatedChemFluxLifted_zero_left_prime
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    truncatedChemFluxLifted p w 0 = 0 := by
  unfold truncatedChemFluxLifted
  rw [Chemotaxis.Paper2.resolverGradReal_zero]; simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem truncatedChemFluxLifted_zero_right_prime
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    truncatedChemFluxLifted p w 1 = 0 := by
  unfold truncatedChemFluxLifted
  rw [Chemotaxis.Paper2.resolverGradReal_one]; simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Continuity of the truncated chemotaxis flux on `[0,1]`.  The flux is
`positivePart(u) · resolverGrad / (1 + R)^β`.  At positive time, `u` is
continuous (from `DT.hcont`), the resolver is continuous (elliptic regularity
on bounded input), and the product/quotient is continuous. -/
theorem truncatedChemFlux_continuousOn_positive_time
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ DT.T) :
    ContinuousOn
      (truncatedChemFluxLifted p
        ((truncatedConjugatePicardLimit p u₀ DT.T) t))
      (Icc (0 : ℝ) 1) := by
  let SD : TruncatedConjugateMildSolutionData p u₀ :=
    truncatedConjugateMildSolutionData_of_data DT
  exact
    truncatedChemFluxLifted_continuousOn_of_abs_ball
      (p := p) (w := (truncatedConjugatePicardLimit p u₀ DT.T) t)
      (M := SD.M) SD.hM
      (SD.hcont t ht htT)
      (SD.hbound t ht htT)
end Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
end
end


