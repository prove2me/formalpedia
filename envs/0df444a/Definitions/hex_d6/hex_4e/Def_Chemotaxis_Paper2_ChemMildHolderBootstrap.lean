-- Prove2me | Definitions.hex_d6.hex_4e.Def_Chemotaxis_Paper2_ChemMildHolderBootstrap
-- name    : Chemotaxis_Paper2_ChemMildHolderBootstrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:50:21.45278+00:00
-- url     : https://prove2.me/theorems/d64ebeb2-826b-57b9-b867-1d5feb1ecdb0
-- title:
--   Spatial Hölder estimates for the Neumann mild formulation
-- statement:
--   Let $I=[0,1]$ and let $S_N$ be the Neumann heat semigroup on $I$. If $G(\cdot,x)$, $G(\cdot,y)$ and $\phi$ are integrable on $[0,t]$ and $|G(s,x)-G(s,y)|\leq\phi(s)|x-y|^\theta$ for almost every $s$, then
--   $$
--   \left|\int_0^t G(s,x)\,ds-\int_0^t G(s,y)\,ds\right|\leq |x-y|^\theta\int_0^t\phi(s)\,ds.
--   $$
--   For $t>0$ and $0<\theta<1$, the initial term $S_N(t)u_0$ satisfies the spatial $\theta$-Hölder estimate for the semigroup acting on bounded data, with data bound $M$, provided $M\geq0$ and the real-line extension of $u_0$ is bounded in absolute value by $M$ and almost everywhere strongly measurable for Lebesgue measure restricted to $I$. The logistic reaction source is continuous on $I$ whenever its input is continuous there. Its real-line extension is jointly measurable in time and space for a jointly measurable trajectory. If $M>0$ and $|u(s,x)|\leq M$ for every $0<s\leq T$ and every $x\in I$, the extended reaction source is bounded in absolute value by $M(a+bM^\alpha)$ for every $0<s\leq T$ and every real spatial argument. Under these bounds, joint measurability and continuity of every spatial slice for $0<s\leq T$, the reaction Duhamel term satisfies a spatial $\theta$-Hölder estimate for $0<t\leq T$ and $0<\theta<1$, with the semigroup value estimate integrated against $(t-s)^{-\theta/2}$. For a jointly measurable trajectory, each Neumann resolvent source coefficient and each real part of a resolvent coefficient is measurable in time. The extended resolvent, its spatial gradient and the extended chemotactic flux are jointly measurable in time and space. Measurability of countable sums of measurable real functions is an auxiliary fact. The gradient weight $(t-s)^{-(1+\theta)/2}$ is integrable on $[0,t]$ for $t>0$ and $0<\theta<1$. For $0\leq t\leq T$, the respective time integral estimates hold under $\theta<2$ and $\theta<1$.
--   $$
--   \int_0^t(t-s)^{-\theta/2}\,ds=\frac{t^{(2-\theta)/2}}{(2-\theta)/2}\leq\frac{T^{(2-\theta)/2}}{(2-\theta)/2},\qquad
--   \int_0^t(t-s)^{-(1+\theta)/2}\,ds\leq\frac{T^{(1-\theta)/2}}{(1-\theta)/2}.
--   $$
--
--   These results give the spatial Hölder estimates for the initial and reaction terms and supply the joint measurability and time integrability needed to integrate the spatial gradient estimate for the chemotactic flux.
-- source:
--   Chemotaxis/Paper2/ChemMildHolderBootstrap.lean, lines 63-428, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e2.hex_98.Def_Chemotaxis_Paper2_ChemMildHolder
import Definitions.hex_c7.hex_37.Def_Chemotaxis_Paper2_IntervalMildPicard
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Filter
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted intervalGradientDuhamelMap IntervalMildSolution)
open Chemotaxis.IntervalMildPicard (HasJointMeasurability HasContinuousSlices GradientMildSolutionData)
open Chemotaxis.IntervalDuhamelIntegrability (intervalDomainLift_aestronglyMeasurable_of_continuous)
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Integral-Minkowski Hölder core.**  If `s ↦ G s a` and `s ↦ G s b` are
interval-integrable on `[0,t]`, the per-slice difference is a.e. dominated by
`φ s · |a−b|^θ`, and `s ↦ φ s` is interval-integrable, then the *integrals* obey
the same Hölder bound with constant `∫₀ᵗ φ`:

  `|∫₀ᵗ G s a ds − ∫₀ᵗ G s b ds| ≤ (∫₀ᵗ φ s ds) · |a − b|^θ`.

This is the only mild-representation algebra the Duhamel legs need: it turns the
committed per-slice heat Hölder bounds into a Hölder bound on the Duhamel integral. -/
theorem holder_of_duhamel_integral {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → ℝ} {H : ℝ → ℝ} {φ : ℝ → ℝ} {dxy : ℝ}
    (hG : IntervalIntegrable G volume 0 t)
    (hH : IntervalIntegrable H volume 0 t)
    (hφ : IntervalIntegrable φ volume 0 t)
    (hbound : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), |G s - H s| ≤ φ s * dxy) :
    |(∫ s in (0:ℝ)..t, G s) - (∫ s in (0:ℝ)..t, H s)|
      ≤ (∫ s in (0:ℝ)..t, φ s) * dxy := by
  rw [← intervalIntegral.integral_sub hG hH]
  calc |∫ s in (0:ℝ)..t, (G s - H s)|
      ≤ ∫ s in (0:ℝ)..t, |G s - H s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ s in (0:ℝ)..t, φ s * dxy :=
        intervalIntegral.integral_mono_ae_restrict ht (hG.sub hH).abs (hφ.mul_const dxy) hbound
    _ = (∫ s in (0:ℝ)..t, φ s) * dxy := by
        rw [intervalIntegral.integral_mul_const]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Gradient-Duhamel Hölder time integrand integrability.**  The chemotaxis leg,
after applying the GRADIENT Hölder lemma slice-by-slice, produces the time integrand
`(t − s)^{−(1+θ)/2}`, integrable on `[0,t]` iff `(1+θ)/2 < 1`, i.e. `θ < 1`. -/
theorem duhamel_holder_gradTime_integrand_integrable {t θ : ℝ} (_ht : 0 < t)
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-((1 + θ) / 2) : ℝ)) volume 0 t := by
  have hr : (-1 : ℝ) < -((1 + θ) / 2) := by linarith
  have hcomp : IntervalIntegrable (fun s : ℝ => s ^ (-((1 + θ) / 2) : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hr
  have hshift := hcomp.comp_sub_left t
  simp only [sub_zero, sub_self] at hshift
  exact hshift.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint measurability of the reaction source family `(s,y) ↦ L(u(s))(y)` from the
order-box trajectory's joint measurability.  Re-derived (the codebase version is
`private`) directly from `hmeas` — `L` is a polynomial in `u`, no resolver. -/
theorem logisticLifted_uncurry_measurable {p : CM2Params}
    {u : ℝ → intervalDomainPoint → ℝ} (hmeas : HasJointMeasurability u) :
    Measurable (Function.uncurry (fun s => logisticLifted p (u s))) := by
  have h_rpow : Measurable (fun x : ℝ => x ^ p.α) := by fun_prop
  have hpow : Measurable (fun q : ℝ × ℝ => (intervalDomainLift (u q.1) q.2) ^ p.α) :=
    h_rpow.comp hmeas
  have hpoly : Measurable (fun q : ℝ × ℝ =>
      intervalDomainLift (u q.1) q.2 *
        (p.a - p.b * (intervalDomainLift (u q.1) q.2) ^ p.α)) :=
    hmeas.mul (measurable_const.sub (measurable_const.mul hpow))
  rw [show Function.uncurry (fun s => logisticLifted p (u s)) =
      fun q : ℝ × ℝ => intervalDomainLift (u q.1) q.2 *
        (p.a - p.b * (intervalDomainLift (u q.1) q.2) ^ p.α) by
    funext q
    by_cases hy : q.2 ∈ Set.Icc (0 : ℝ) 1
    · simp [Function.uncurry, logisticLifted,
        Chemotaxis.IntervalDomainExistence.intervalLogisticSource, intervalDomainLift, hy]
    · simp [Function.uncurry, logisticLifted, intervalDomainLift, hy]]
  exact hpoly
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform order-box bound on the reaction source: `|L(u(s))(y)| ≤ M(a+bMᵅ)`. -/
theorem logisticLifted_orderBox_bound {p : CM2Params} {M : ℝ} (hM : 0 < M)
    {u : ℝ → intervalDomainPoint → ℝ} {T : ℝ}
    (hbound : ∀ t, 0 < t → t ≤ T → ∀ x, |u t x| ≤ M)
    (s : ℝ) (hs0 : 0 < s) (hsT : s ≤ T) (y : ℝ) :
    |logisticLifted p (u s) y| ≤ M * (p.a + p.b * M ^ p.α) :=
  Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
    p hM (fun x => hbound s hs0 hsT x) y
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Leg 1 — the `S(t)u₀` term is Hölder.**  Direct application of the committed
value Hölder bound with `Cf = M` (the order-box bound on `u₀`). -/
theorem holderLeg_initial {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t θ : ℝ} (ht : 0 < t) (hθ0 : 0 < θ) (hθ1 : θ < 1) (x y : intervalDomainPoint) :
    |intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
        - intervalFullSemigroupOperator t (intervalDomainLift u₀) y.1|
      ≤ (2 : ℝ) ^ (1 - θ) * gradSmoothingConst ^ θ
          * t ^ (-(θ / 2) : ℝ) * M * |x.1 - y.1| ^ θ := by
  have _ := p
  have _ := hM
  exact neumannHeat_Linf_to_Ctheta ht hθ0 hθ1 hu₀_meas hu₀ x.1 y.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Per-slice continuity of the reaction source (subtype function). -/
theorem intervalLogisticSource_continuous {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hw : Continuous w) :
    Continuous (Chemotaxis.IntervalDomainExistence.intervalLogisticSource p w) := by
  unfold Chemotaxis.IntervalDomainExistence.intervalLogisticSource
  exact hw.mul (continuous_const.sub
    (continuous_const.mul (hw.rpow_const (fun _ => Or.inr p.hα.le))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Leg 3 — the reaction Duhamel term `∫₀ᵗ S(t−s)L(u(s)) ds` is Hölder.**
Per-slice value Hölder (`Cf = C_L = M(a+bMᵅ)`) integrated against the integrable
time integrand `(t−s)^{−θ/2}` via `holder_of_duhamel_integral`. -/
theorem holderLeg_reaction {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    {T M : ℝ} (hM : 0 < M)
    (hbound : ∀ t, 0 < t → t ≤ T → ∀ x, |u t x| ≤ M)
    (hcont : HasContinuousSlices T u) (hmeas : HasJointMeasurability u)
    {t θ : ℝ} (ht : 0 < t) (htT : t ≤ T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (x y : intervalDomainPoint) :
    |(∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1)
        - (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) y.1)|
      ≤ (∫ s in (0:ℝ)..t,
            (2 : ℝ) ^ (1 - θ) * gradSmoothingConst ^ θ
              * (t - s) ^ (-(θ / 2) : ℝ) * (M * (p.a + p.b * M ^ p.α)))
        * |x.1 - y.1| ^ θ := by
  set CL : ℝ := M * (p.a + p.b * M ^ p.α) with hCL
  have hCL_nn : 0 ≤ CL := by
    rw [hCL]; exact mul_nonneg hM.le (by have := p.ha; have := p.hb; positivity)
  -- the time-cutoff source, globally bounded by CL, measurable, agreeing on (0,t]
  set f : ℝ → ℝ → ℝ :=
    fun s y => if 0 < s ∧ s ≤ T then logisticLifted p (u s) y else 0 with hf
  have hf_bdd : ∀ s yy, |f s yy| ≤ CL := by
    intro s yy; simp only [hf]; split_ifs with h
    · exact logisticLifted_orderBox_bound hM hbound s h.1 h.2 yy
    · simpa using hCL_nn
  have hf_meas : Measurable (Function.uncurry f) := by
    have hbase := logisticLifted_uncurry_measurable (p := p) (u := u) hmeas
    simp only [hf]
    refine Measurable.ite ?_ hbase measurable_const
    exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isClosed_Iic.preimage continuous_fst).measurableSet)
  -- raw source = cutoff source on (0,t]; the two interval integrals agree
  have hcongr : ∀ z : ℝ,
      (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) z)
        = ∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (f s) z := by
    intro z
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun s hs => ?_))
    rw [Set.uIoc_of_le ht.le] at hs
    have hmem : (0 < s ∧ s ≤ T) := ⟨hs.1, le_trans hs.2 htT⟩
    simp only [hf, if_pos hmem]
  rw [hcongr x.1, hcongr y.1]
  -- φ s = 2^{1−θ} C∇^θ (t−s)^{−θ/2} CL, interval-integrable on [0,t]
  have hφ_int : IntervalIntegrable
      (fun s : ℝ => (2 : ℝ) ^ (1 - θ) * gradSmoothingConst ^ θ
        * (t - s) ^ (-(θ / 2) : ℝ) * CL) volume 0 t := by
    have h0 := duhamel_holder_time_integrand_integrable ht hθ0 (show θ < 2 by linarith)
    have h1 := h0.const_mul ((2 : ℝ) ^ (1 - θ) * gradSmoothingConst ^ θ)
    have h2 := h1.mul_const CL
    exact h2.congr (fun s _ => by ring)
  -- generic integral-Minkowski with per-slice value Hölder bound
  refine holder_of_duhamel_integral ht.le
    (Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      ht hf_meas hCL_nn hf_bdd x.1)
    (Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      ht hf_meas hCL_nn hf_bdd y.1)
    hφ_int ?_
  -- a.e. on [0,t]: the per-slice value Hölder bound
  have hne : ∀ᵐ s ∂volume, s ≠ t := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]; exact Real.volume_singleton
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [hne] with s hs_ne hs_mem
  have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs_mem.2 hs_ne)
  have hfs_meas : AEStronglyMeasurable (f s) (intervalMeasure 1) := by
    simp only [hf]; by_cases h : 0 < s ∧ s ≤ T
    · simp only [if_pos h]
      exact intervalDomainLift_aestronglyMeasurable_of_continuous
        (intervalLogisticSource_continuous (hcont s h.1 h.2))
    · simp only [if_neg h]; exact aestronglyMeasurable_const
  exact neumannHeat_Linf_to_Ctheta hts hθ0 hθ1 hfs_meas (hf_bdd s) x.1 y.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem measurable_tsum_nat_prime {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun a : α => ∑' n : ℕ, f n a) := by
  classical
  let L := SummationFilter.unconditional ℕ
  set S : Finset ℕ → α → ℝ := fun s a => ∑ n ∈ s, f n a with hSdef
  have hS_meas : ∀ s, StronglyMeasurable (S s) := fun s =>
    (Finset.measurable_sum _ (fun n _ => hf n)).stronglyMeasurable
  set C : Set α := {a | ∃ c : ℝ, Tendsto (fun s : Finset ℕ => S s a) L.filter (nhds c)}
    with hCdef
  have hC_meas : MeasurableSet C := by
    simpa [C] using MeasureTheory.StronglyMeasurable.measurableSet_exists_tendsto
      (l := L.filter) (f := S) hS_meas
  have hlim_meas : Measurable (fun a : α =>
      L.filter.limUnder (fun s : Finset ℕ => S s a)) :=
    (MeasureTheory.StronglyMeasurable.limUnder (l := L.filter) hS_meas).measurable
  have h_eq : (fun a : α => ∑' n : ℕ, f n a) =
      fun a : α => if a ∈ C then L.filter.limUnder (fun s : Finset ℕ => S s a) else 0 := by
    funext a
    by_cases ha : a ∈ C
    · simp only [ha, if_true]
      rcases ha with ⟨c, hc⟩
      exact (Summable.hasSum ⟨c, hc⟩).limUnder_eq.symm
    · simp only [ha, if_false]
      exact tsum_eq_zero_of_not_summable (fun hs => ha ⟨∑' n : ℕ, f n a, hs.hasSum⟩)
  rw [h_eq]
  exact Measurable.ite hC_meas hlim_meas measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem resolverSourceCoeff_time_measurable
    {p : CM2Params} {w : ℝ → intervalDomainPoint → ℝ}
    (hum : HasJointMeasurability w) (k : ℕ) :
    Measurable (fun s : ℝ => Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p (w s) k) := by
  set src : ℝ → ℝ → ℂ :=
    fun s x => ((p.ν * intervalDomainLift (w s) x ^ p.γ : ℝ) : ℂ) with hsrc_def
  have hsrc_meas : Measurable (fun q : ℝ × ℝ => src q.1 q.2) := by
    have h_rpow : Measurable (fun x : ℝ => x ^ p.γ) := by fun_prop
    have hpow : Measurable (fun q : ℝ × ℝ =>
        intervalDomainLift (w q.1) q.2 ^ p.γ) := h_rpow.comp hum
    have hreal : Measurable (fun q : ℝ × ℝ =>
        p.ν * intervalDomainLift (w q.1) q.2 ^ p.γ) := measurable_const.mul hpow
    exact Complex.continuous_ofReal.measurable.comp hreal
  have hraw : ∀ n : ℕ, Measurable (fun s : ℝ =>
      Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff
        (fun x : ℝ => src s x) n) := by
    intro n
    set F : ℝ × ℝ → ℂ :=
      fun q => (Real.cos ((n : ℝ) * Real.pi * q.2) : ℂ) * src q.1 q.2 with hF_def
    have hF : Measurable F := by
      have hcos : Measurable (fun q : ℝ × ℝ =>
          (Real.cos ((n : ℝ) * Real.pi * q.2) : ℂ)) := by fun_prop
      exact hcos.mul hsrc_meas
    have hI : StronglyMeasurable (fun s : ℝ =>
        ∫ x : ℝ, F (s, x) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
      MeasureTheory.StronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) hF.stronglyMeasurable
    have hfun : (fun s : ℝ =>
        Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff
          (fun x : ℝ => src s x) n) =
        fun s : ℝ => ∫ x : ℝ, F (s, x) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      funext s
      rw [Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff,
        intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    rw [hfun]; exact hI.measurable
  have hcoeff_real : Measurable (fun s : ℝ =>
      Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff
        (fun x : ℝ => src s x) k) := by
    by_cases hk : k = 0
    · subst k
      have hre : Measurable (fun s : ℝ =>
          (Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff
            (fun x : ℝ => src s x) 0).re) :=
        Complex.continuous_re.measurable.comp (hraw 0)
      simpa [Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff] using hre
    · have hre : Measurable (fun s : ℝ =>
          (Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff
            (fun x : ℝ => src s x) k).re) :=
        Complex.continuous_re.measurable.comp (hraw k)
      simpa [Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff, hk] using
        (hre.const_mul (2 : ℝ))
  have hcomplex : Measurable (fun s : ℝ =>
      ((Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff
        (fun x : ℝ => src s x) k : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hcoeff_real
  simpa [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff, hsrc_def] using hcomplex
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem resolverCoeff_re_time_measurable
    {p : CM2Params} {w : ℝ → intervalDomainPoint → ℝ}
    (hum : HasJointMeasurability w) (k : ℕ) :
    Measurable (fun s : ℝ => (Chemotaxis.PDE.intervalNeumannResolverCoeff p (w s) k).re) := by
  have hsource := resolverSourceCoeff_time_measurable (p := p) (w := w) hum k
  have hcoeff : Measurable (fun s : ℝ =>
      Chemotaxis.PDE.intervalNeumannResolverCoeff p (w s) k) := by
    unfold Chemotaxis.PDE.intervalNeumannResolverCoeff
    unfold Chemotaxis.PDE.ResolventEstimate.shiftedNeumannResolventCoeff
    exact measurable_const.mul hsource
  exact Complex.continuous_re.measurable.comp hcoeff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem resolverR_lift_uncurry_measurable
    {p : CM2Params} {w : ℝ → intervalDomainPoint → ℝ}
    (hum : HasJointMeasurability w) :
    Measurable (fun q : ℝ × ℝ =>
      intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p (w q.1)) q.2) := by
  have hseries : Measurable (fun q : ℝ × ℝ =>
      ∑' k : ℕ,
        (Chemotaxis.PDE.intervalNeumannResolverCoeff p (w q.1) k).re *
          unitIntervalCosineMode k q.2) := by
    refine measurable_tsum_nat_prime ?_
    intro k
    have hcoeff : Measurable (fun q : ℝ × ℝ =>
        (Chemotaxis.PDE.intervalNeumannResolverCoeff p (w q.1) k).re) :=
      (resolverCoeff_re_time_measurable (p := p) (w := w) hum k).comp measurable_fst
    have hmode : Measurable (fun q : ℝ × ℝ => unitIntervalCosineMode k q.2) := by
      unfold unitIntervalCosineMode; fun_prop
    exact hcoeff.mul hmode
  have hfun : (fun q : ℝ × ℝ =>
      intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p (w q.1)) q.2) =
      fun q : ℝ × ℝ =>
        if q.2 ∈ Set.Icc (0 : ℝ) 1 then
          ∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverCoeff p (w q.1) k).re *
              unitIntervalCosineMode k q.2
        else 0 := by
    funext q
    by_cases hy : q.2 ∈ Set.Icc (0 : ℝ) 1
    · simp [intervalDomainLift, Chemotaxis.PDE.intervalNeumannResolverR, hy]
    · simp [intervalDomainLift, hy]
  rw [hfun]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd) hseries measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem resolverGradReal_uncurry_measurable
    {p : CM2Params} {w : ℝ → intervalDomainPoint → ℝ}
    (hum : HasJointMeasurability w) :
    Measurable (fun q : ℝ × ℝ => Chemotaxis.Paper2.resolverGradReal p (w q.1) q.2) := by
  unfold Chemotaxis.Paper2.resolverGradReal
  refine measurable_tsum_nat_prime ?_
  intro k
  have hcoeff : Measurable (fun q : ℝ × ℝ =>
      (Chemotaxis.PDE.intervalNeumannResolverCoeff p (w q.1) k).re) :=
    (resolverCoeff_re_time_measurable (p := p) (w := w) hum k).comp measurable_fst
  have hmode : Measurable (fun q : ℝ × ℝ =>
      -((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * q.2)) := by fun_prop
  exact hcoeff.mul hmode
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint measurability of the chemotaxis source family `(s,y) ↦ Q(u(s))(y)`. -/
theorem chemFluxLifted_uncurry_measurable {p : CM2Params}
    {u : ℝ → intervalDomainPoint → ℝ} (hmeas : HasJointMeasurability u) :
    Measurable (Function.uncurry (fun s => chemFluxLifted p (u s))) := by
  have hR := resolverR_lift_uncurry_measurable (p := p) (w := u) hmeas
  have hG := resolverGradReal_uncurry_measurable (p := p) (w := u) hmeas
  have hden_base : Measurable (fun q : ℝ × ℝ =>
      1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p (u q.1)) q.2) :=
    measurable_const.add hR
  have h_rpow : Measurable (fun x : ℝ => x ^ p.β) := by fun_prop
  have hden : Measurable (fun q : ℝ × ℝ =>
      (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p (u q.1)) q.2) ^ p.β) :=
    h_rpow.comp hden_base
  have hnum : Measurable (fun q : ℝ × ℝ =>
      intervalDomainLift (u q.1) q.2 * Chemotaxis.Paper2.resolverGradReal p (u q.1) q.2) :=
    hmeas.mul hG
  exact hnum.div hden
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Closed form + `T`-uniform bound for the reaction time integral:
`∫₀ᵗ (t−s)^{−θ/2} ds = t^{(2−θ)/2}/((2−θ)/2) ≤ T^{(2−θ)/2}/((2−θ)/2)` for `0≤t≤T`. -/
theorem duhamel_time_integral_le {t T θ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hθ2 : θ < 2) :
    (∫ s in (0:ℝ)..t, (t - s) ^ (-(θ / 2) : ℝ))
      ≤ T ^ (-(θ / 2) + 1) / (-(θ / 2) + 1) := by
  have hr : (-1 : ℝ) < -(θ / 2) := by linarith
  have hcomp : (∫ s in (0:ℝ)..t, (t - s) ^ (-(θ / 2) : ℝ))
      = ∫ x in (t - t)..(t - 0), x ^ (-(θ / 2) : ℝ) :=
    intervalIntegral.integral_comp_sub_left (fun x => x ^ (-(θ / 2) : ℝ)) t
  rw [hcomp, sub_self, sub_zero, integral_rpow (Or.inl hr)]
  have hexp : 0 < -(θ / 2) + 1 := by linarith
  have h0 : (0 : ℝ) ^ (-(θ / 2) + 1) = 0 := Real.zero_rpow (ne_of_gt hexp)
  rw [h0, sub_zero]
  gcongr
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Closed form + `T`-uniform bound for the chemotaxis (gradient) time integral:
`∫₀ᵗ (t−s)^{−(1+θ)/2} ds ≤ T^{(1−θ)/2}/((1−θ)/2)` for `0≤t≤T`, `θ<1`. -/
theorem duhamel_gradTime_integral_le {t T θ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hθ1 : θ < 1) :
    (∫ s in (0:ℝ)..t, (t - s) ^ (-((1 + θ) / 2) : ℝ))
      ≤ T ^ (-((1 + θ) / 2) + 1) / (-((1 + θ) / 2) + 1) := by
  have hr : (-1 : ℝ) < -((1 + θ) / 2) := by linarith
  have hcomp : (∫ s in (0:ℝ)..t, (t - s) ^ (-((1 + θ) / 2) : ℝ))
      = ∫ x in (t - t)..(t - 0), x ^ (-((1 + θ) / 2) : ℝ) :=
    intervalIntegral.integral_comp_sub_left (fun x => x ^ (-((1 + θ) / 2) : ℝ)) t
  rw [hcomp, sub_self, sub_zero, integral_rpow (Or.inl hr)]
  have hexp : 0 < -((1 + θ) / 2) + 1 := by linarith
  have h0 : (0 : ℝ) ^ (-((1 + θ) / 2) + 1) = 0 := Real.zero_rpow (ne_of_gt hexp)
  rw [h0, sub_zero]
  gcongr
end
end Chemotaxis.Paper2
end


