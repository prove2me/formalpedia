-- Prove2me | Definitions.hex_67.hex_b7.Def_Chemotaxis_Paper2_ChemMildC1etaUncond
-- name    : Chemotaxis_Paper2_ChemMildC1etaUncond
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:58:31.055644+00:00
-- url     : https://prove2.me/theorems/67b75fc8-2d17-527f-adf4-aac72e927fca
-- title:
--   Hölder constants for initial and reaction gradients and the time-cutoff logistic source
-- statement:
--   Let $C_\nabla$ and $C_2$ be the gradient and second-derivative smoothing constants for the full Neumann heat operator on $[0,1]$, and set $A_\eta=2^{1-\eta}C_2^\eta C_\nabla^{1-\eta}$. The collection defines the initial and reaction gradient Hölder constants by
--   $$
--   K_0(t,\eta,C_0)=A_\eta t^{-(1+\eta)/2}C_0,\qquad K_L(t,\eta,C_L)=\int_0^t A_\eta(t-s)^{-(1+\eta)/2}C_L\,ds.
--   $$
--   For $t>0$ and $0<\eta<1$, these are the respective constants in the difference bound $|g(x)-g(y)|\le K|x-y|^\eta$ for every $x\in[0,1]$ and every $y\in[0,1]$. The initial estimate assumes almost everywhere strong measurability for the interval measure and $|u_0(y)|\le C_0$ for all real $y$. The reaction estimate assumes a jointly measurable source with $C_L\ge0$ and $|L(s,y)|\le C_L$ for all real $s,y$. The collection also defines a time-cutoff source equal to the spatially lifted logistic reaction for $0<s\le T$ and zero otherwise. Joint measurability of the trajectory gives joint measurability of both the lifted reaction and the cutoff source. If $M>0$ and $|u(s,x)|\le M$ for every $0<s\le T$ and every $x\in[0,1]$, then the absolute value of the cutoff source is at most the nonnegative constant $M(a+bM^\alpha)$ at every real time and spatial argument.
--
--   The constants quantify the spatial Hölder moduli of the initial and reaction gradients on the closed interval. The cutoff and its auxiliary bounds give a jointly measurable, globally bounded reaction source to which the reaction estimate applies.
-- source:
--   Chemotaxis/Paper2/ChemMildC1etaUncond.lean, lines 96-245, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_51.hex_45.Def_Chemotaxis_Paper2_ChemMildC1etaConsequences
import Definitions.hex_d6.hex_4e.Def_Chemotaxis_Paper2_ChemMildHolderBootstrap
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
import Mathlib.Analysis.Normed.Group.AddCircle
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData HasJointMeasurability)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The explicit `η`-Holder constant for the derivative of the homogeneous initial
value leg `S(t)u₀`. -/
noncomputable def initialValueLegDerivHolderConst (t η Cu₀ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - η) *
    (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)) *
      t ^ (-((1 + η) / 2) : ℝ) * Cu₀
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The explicit `η`-Holder constant for the derivative of the reaction Duhamel leg. -/
noncomputable def reactionDerivLegHolderConst (t η CL : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    (2 : ℝ) ^ (1 - η) *
      (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)) *
        (t - s) ^ (-((1 + η) / 2) : ℝ) * CL
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Time-cutoff logistic source, matching `logisticLifted p (u s)` on `0 < s ≤ T`.
This is the reaction-source analogue of `chemFluxCthetaCutoffSource`. -/
noncomputable def logisticCutoffSource
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (T : ℝ) :
    ℝ → ℝ → ℝ :=
  fun s y => if 0 < s ∧ s ≤ T then logisticLifted p (u s) y else 0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint measurability of the lifted logistic source from the mild-solution
joint-measurability field. -/
theorem logisticLifted_joint_measurable_of_hasJoint
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    (hum : HasJointMeasurability u) :
    Measurable (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) := by
  have h_rpow : Measurable (fun x : ℝ => x ^ p.α) := by fun_prop
  have hpow :
      Measurable (fun q : ℝ × ℝ =>
        (intervalDomainLift (u q.1) q.2) ^ p.α) :=
    h_rpow.comp hum
  have hpoly :
      Measurable (fun q : ℝ × ℝ =>
        intervalDomainLift (u q.1) q.2 *
          (p.a - p.b * (intervalDomainLift (u q.1) q.2) ^ p.α)) :=
    hum.mul (measurable_const.sub (measurable_const.mul hpow))
  rw [show
      (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) =
        fun q : ℝ × ℝ =>
          intervalDomainLift (u q.1) q.2 *
            (p.a - p.b * (intervalDomainLift (u q.1) q.2) ^ p.α) by
    funext q
    by_cases hy : q.2 ∈ Set.Icc (0 : ℝ) 1
    · simp [logisticLifted, Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
        intervalDomainLift, hy]
    · simp [logisticLifted, intervalDomainLift, hy]]
  exact hpoly
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The time-cutoff logistic source is jointly measurable. -/
theorem logisticCutoffSource_measurable
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {T : ℝ}
    (hum : HasJointMeasurability u) :
    Measurable (Function.uncurry (logisticCutoffSource p u T)) := by
  have hsource : Measurable (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) :=
    logisticLifted_joint_measurable_of_hasJoint hum
  have hcut :
      Measurable
        (fun q : ℝ × ℝ =>
          if 0 < q.1 ∧ q.1 ≤ T then logisticLifted p (u q.1) q.2 else 0) := by
    refine Measurable.ite ?_ hsource measurable_const
    exact (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      (isClosed_Iic.preimage continuous_fst).measurableSet
  have hsimpa := hcut
  exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Nonnegativity of the standard logistic-source sup bound. -/
theorem logisticCutoffSource_boundConst_nonneg
    {p : CM2Params} {M : ℝ} (hM : 0 < M) :
    0 ≤ M * (p.a + p.b * M ^ p.α) :=
  mul_nonneg hM.le
    (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM.le _)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Global bound for the time-cutoff logistic source, using the mild ball bound
inside the active time window and the nonnegative bound constant outside it. -/
theorem logisticCutoffSource_bound
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {T M : ℝ}
    (hM : 0 < M)
    (hbound : ∀ s, 0 < s → s ≤ T → ∀ x, |u s x| ≤ M) :
    ∀ s y, |logisticCutoffSource p u T s y| ≤
      M * (p.a + p.b * M ^ p.α) := by
  intro s y
  by_cases hwin : 0 < s ∧ s ≤ T
  · rw [logisticCutoffSource, if_pos hwin]
    exact Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p hM (fun z => hbound s hwin.1 hwin.2 z) y
  · rw [logisticCutoffSource, if_neg hwin]
    simpa using logisticCutoffSource_boundConst_nonneg (p := p) hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The derivative of the homogeneous initial value leg is `η`-Holder on `[0,1]`. -/
theorem initialValueLeg_deriv_holder_Icc
    {t η : ℝ} (ht : 0 < t) (hη0 : 0 < η) (hη1 : η < 1)
    {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    {Cu₀ : ℝ} (hu₀_bdd : ∀ y, |u₀ y| ≤ Cu₀) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      |deriv (initialValueLeg t u₀) x - deriv (initialValueLeg t u₀) y|
        ≤ initialValueLegDerivHolderConst t η Cu₀ * |x - y| ^ η := by
  intro x _ y _
  have hsimpa := (gradLeg_holder_global ht hη0 hη1 hu₀_meas hu₀_bdd x y)
  simp only [initialValueLegDerivHolderConst, ge_iff_le] at hsimpa ⊢; exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The derivative of the reaction Duhamel leg is `η`-Holder on `[0,1]` for a bounded
measurable source. -/
theorem reactionDerivLeg_holder_Icc
    {t η : ℝ} (ht : 0 < t) (hη0 : 0 < η) (hη1 : η < 1)
    {L : ℝ → ℝ → ℝ}
    (hL_meas : Measurable (Function.uncurry L))
    {CL : ℝ} (hCL_nn : 0 ≤ CL) (hL_bdd : ∀ s y, |L s y| ≤ CL) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      |reactionDerivLeg t L x - reactionDerivLeg t L y|
        ≤ reactionDerivLegHolderConst t η CL * |x - y| ^ η := by
  intro x _ y _
  unfold reactionDerivLeg reactionDerivLegHolderConst
  have hφ_int : IntervalIntegrable
      (fun s : ℝ => (2 : ℝ) ^ (1 - η) *
        (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)) *
        (t - s) ^ (-((1 + η) / 2) : ℝ) * CL) volume 0 t := by
    have h0 := duhamel_holder_gradTime_integrand_integrable ht hη0 hη1
    have h1 := h0.const_mul ((2 : ℝ) ^ (1 - η) *
      (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)))
    have h2 := h1.mul_const CL
    exact h2.congr (fun s _ => by ring)
  refine holder_of_duhamel_integral ht.le
    (Chemotaxis.IntervalDuhamelIntegrability.gradDuhamel_intervalIntegrable_of_joint_measurable
      ht hL_meas hCL_nn hL_bdd x)
    (Chemotaxis.IntervalDuhamelIntegrability.gradDuhamel_intervalIntegrable_of_joint_measurable
      ht hL_meas hCL_nn hL_bdd y)
    hφ_int ?_
  have hne : ∀ᵐ s ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [hne] with s hs_ne hs_mem
  have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs_mem.2 hs_ne)
  have hLs_meas : AEStronglyMeasurable (L s)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    exact (hL_meas.comp measurable_prodMk_left).aestronglyMeasurable
  exact neumannHeatGradient_Linf_to_Ctheta hts hη0 hη1 hLs_meas
    (hL_bdd s) x y
end
end Chemotaxis.Paper2
end


