-- Prove2me | Definitions.hex_2e.hex_80.Def_Chemotaxis_Paper2_IntervalConjugateConePreserved
-- name    : Chemotaxis_Paper2_IntervalConjugateConePreserved
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:10:25.989896+00:00
-- url     : https://prove2.me/theorems/2e800485-3398-51e5-9e39-91a7fba470a9
-- title:
--   Preservation of spatial continuity by the conjugate Duhamel map
-- statement:
--   On the Neumann interval $[0,1]$, assume that the zero extension of the initial datum is measurable and bounded in absolute value by $B_0\ge 0$. On the prescribed time window, assume uniform absolute bounds $C_Q,C_L\ge 0$ for the chemotactic and reaction sources, the stated slice-wise integrability and measurability of the flux, and joint measurability of both source families. The output of the conjugate Duhamel map then satisfies
--   $$
--   \text{For every }0<t\le T,\qquad x\longmapsto \mathcal P(u)(t,x)\text{ is continuous on }[0,1].
--   $$
--
--   The result supplies the continuous-slice property of the Duhamel output. It makes no assertion of positivity preservation.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateConePreserved.lean, lines 41-127, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b4.hex_dc.Def_Chemotaxis_Paper2_IntervalConjugateKernelJointMeas
import Definitions.hex_8c.hex_16.Def_Chemotaxis_Paper2_IntervalMildPicardThreshold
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
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalConjugateConePreserved
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateDuhamelMap intervalConjugateKernelOperator
  intervalConjugateKernelOperator_abs_le)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant)
open Chemotaxis.IntervalConjugateKernelJointMeas (intervalConjugateKernelOperator_continuous_of_bounded
  intervalConjugateKernelOperator_s_param_joint_measurable)
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_joint_measurable_prime
  variable_interval_integral_measurable_prime
  intervalFullSemigroupOperator_s_param_joint_measurable_prime)
variable {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Continuous-slices preservation** for the conjugate map.  Inputs: the
homogeneous-leg data (`u₀` lift bounded + measurable, horizon), the uniform
window sup bounds `CQ`, `CL`, the per-slice flux integrability/measurability,
and joint measurability of the two source families. -/
theorem intervalConjugateDuhamelMap_hasContinuousSlices_of_ball
    {T B0 CQ CL : ℝ} (hB0 : 0 ≤ B0) (hCQ : 0 ≤ CQ) (hCL : 0 ≤ CL)
    (hLift_bound : ∀ y, |intervalDomainLift u₀ y| ≤ B0)
    (hLift_meas : Measurable (intervalDomainLift u₀))
    {w : ℝ → intervalDomainPoint → ℝ}
    (hQ_meas : Measurable (Function.uncurry (fun s y => chemFluxLifted p (w s) y)))
    (hL_meas : Measurable (Function.uncurry (fun s y => logisticLifted p (w s) y)))
    (hQ_slice_int : ∀ s, 0 < s → s ≤ T →
      Integrable (chemFluxLifted p (w s)) (intervalMeasure 1))
    (hL_slice_meas : ∀ s, AEStronglyMeasurable (logisticLifted p (w s)) (intervalMeasure 1))
    (hQ_bound : ∀ s, 0 < s → s ≤ T → ∀ y : ℝ, |chemFluxLifted p (w s) y| ≤ CQ)
    (hL_bound : ∀ s, 0 < s → s ≤ T → ∀ y : ℝ, |logisticLifted p (w s) y| ≤ CL) :
    HasContinuousSlices T (fun t x => intervalConjugateDuhamelMap p u₀ w t x) := by
  have _ := hCQ
  intro t ht htT
  set Cg := heatGradientLinftyLinftyConstant with hCg
  have hCg_nn : 0
    ≤ Cg := Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hne_t : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]; exact Real.volume_singleton
  have hL_joint :
      Measurable (fun r : (ℝ × ℝ) × ℝ =>
        intervalFullSemigroupOperator (r.1.1 - r.2) (logisticLifted p (w r.2)) r.1.2) :=
    intervalFullSemigroupOperator_s_param_joint_measurable_prime hL_meas
  have hB_joint :
      Measurable (fun r : (ℝ × ℝ) × ℝ =>
        intervalConjugateKernelOperator (r.1.1 - r.2) (chemFluxLifted p (w r.2)) r.1.2) :=
    intervalConjugateKernelOperator_s_param_joint_measurable hQ_meas
  have hVal_cont : Continuous (fun x : intervalDomainPoint =>
      ∫ s in (0 : ℝ)..t, intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1) := by
    refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
      (F := fun x : intervalDomainPoint => fun s : ℝ =>
        intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1)
      (bound := fun _ : ℝ => CL) ?_ ?_ intervalIntegrable_const ?_
    · intro x
      have hmap : Measurable (fun s : ℝ => (((t, x.1), s) : (ℝ × ℝ) × ℝ)) :=
        measurable_const.prodMk measurable_id
      exact (hL_joint.comp hmap).aestronglyMeasurable
    · intro x
      filter_upwards [hne_t] with s hsne hsI
      rw [Set.uIoc_of_le ht.le] at hsI
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hsI.2 hsne)
      rw [Real.norm_eq_abs]
      exact Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_Linfty_bound
        hts hCL (hL_bound s hsI.1 (hsI.2.trans htT)) x.1
    · filter_upwards [hne_t] with s hsne hsI
      rw [Set.uIoc_of_le ht.le] at hsI
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hsI.2 hsne)
      exact
        (Chemotaxis.IntervalDuhamelIntegrability.intervalFullSemigroupOperator_continuous_of_bounded
        hts hCL (hL_bound s hsI.1 (hsI.2.trans htT)) (hL_slice_meas s)).comp continuous_subtype_val
  have hB_cont : Continuous (fun x : intervalDomainPoint =>
      ∫ s in (0 : ℝ)..t, intervalConjugateKernelOperator (t - s) (chemFluxLifted p (w s)) x.1) := by
    refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
      (F := fun x : intervalDomainPoint => fun s : ℝ =>
        intervalConjugateKernelOperator (t - s) (chemFluxLifted p (w s)) x.1)
      (bound := fun s : ℝ => Cg * CQ * (t - s) ^ (-(1 / 2) : ℝ)) ?_ ?_
      (((Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul
        (Cg * CQ))) ?_
    · intro x
      have hmap : Measurable (fun s : ℝ => (((t, x.1), s) : (ℝ × ℝ) × ℝ)) :=
        measurable_const.prodMk measurable_id
      exact (hB_joint.comp hmap).aestronglyMeasurable
    · intro x
      filter_upwards [hne_t] with s hsne hsI
      rw [Set.uIoc_of_le ht.le] at hsI
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hsI.2 hsne)
      rw [Real.norm_eq_abs]
      have h := intervalConjugateKernelOperator_abs_le hts
        (hQ_slice_int s hsI.1 (hsI.2.trans htT)) (hQ_bound s hsI.1 (hsI.2.trans htT)) x.1
      calc |intervalConjugateKernelOperator (t - s) (chemFluxLifted p (w s)) x.1|
          ≤ Cg * (t - s) ^ (-(1 / 2) : ℝ) * CQ := by rw [hCg]; exact h
        _ = Cg * CQ * (t - s) ^ (-(1 / 2) : ℝ) := by ring
    · filter_upwards [hne_t] with s hsne hsI
      rw [Set.uIoc_of_le ht.le] at hsI
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hsI.2 hsne)
      exact intervalConjugateKernelOperator_continuous_of_bounded hts
        (hQ_slice_int s hsI.1 (hsI.2.trans htT)) (hQ_bound s hsI.1 (hsI.2.trans htT))
  have hSg_cont : Continuous (fun x : intervalDomainPoint =>
      intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1) :=
    (Chemotaxis.IntervalDuhamelIntegrability.intervalFullSemigroupOperator_continuous_of_bounded
      ht hB0 hLift_bound hLift_meas.aestronglyMeasurable).comp continuous_subtype_val
  exact ((hSg_cont.add (continuous_const.mul hB_cont)).add hVal_cont)
end Chemotaxis.IntervalConjugateConePreserved
end
end


