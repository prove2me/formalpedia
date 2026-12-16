-- Prove2me | Definitions.hex_40.hex_54.Def_Chemotaxis_Paper2_IntervalConjugateLogisticDiffBall
-- name    : Chemotaxis_Paper2_IntervalConjugateLogisticDiffBall
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:34.245417+00:00
-- url     : https://prove2.me/theorems/4054b005-f536-5680-8ba6-8875bd830a00
-- title:
--   Logistic Duhamel Difference Estimate on a Supremum Norm Ball
-- statement:
--   Let $T>0$, $M>0$, $C_L\ge 0$, and $d\ge 0$. For the logistic reaction $L(z)=z(a-bz^\alpha)$, assume that $|L(z_1)-L(z_2)|\le C_L|z_1-z_2|$ for every $z_1,z_2\in\mathbb R$ with $|z_1|\le M$ and $|z_2|\le M$. For two profiles $u$ and $w$ in the radius-$M$ ball with supremum distance at most $d$, the difference of their logistic Neumann Duhamel terms is bounded by
--   $$
--   \bigl|\mathcal D_L[u](t,x)-\mathcal D_L[w](t,x)\bigr|\le T C_L d,
--   \qquad (t,x)\in[0,T]\times[0,1].
--   $$
--
--   The estimate controls the value contribution of the logistic reaction to the mild evolution by the distance between the two input profiles, using only a Lipschitz constant on their common range.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateLogisticDiffBall.lean, lines 33-158, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
namespace Chemotaxis.IntervalConjugateLogisticDiffBall
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalMildPicardThreshold (logisticLifted_time_cutoff_measurable_prime)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Logistic value-Duhamel difference bound on the ball.**
`CL` is supplied as the logistic Lipschitz constant valid on `[−M,M]`. -/
theorem logistic_duhamel_diff_bound_of_ball
    (p : CM2Params) {T M CL d : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hCL_nn : 0 ≤ CL) (hd_nn : 0 ≤ d)
    (hCL_lip : ∀ u₁ u₂ : ℝ, |u₁| ≤ M → |u₂| ≤ M →
      |u₁ * (p.a - p.b * u₁ ^ p.α) - u₂ * (p.a - p.b * u₂ ^ p.α)| ≤ CL * |u₁ - u₂|)
    {u w : ℝ → intervalDomainPoint → ℝ}
    (hub : ∀ t, 0 < t → t ≤ T → ∀ x, |u t x| ≤ M)
    (hun : ∀ t, 0 < t → t ≤ T → ∀ x, 0 ≤ u t x)
    (hwb : ∀ t, 0 < t → t ≤ T → ∀ x, |w t x| ≤ M)
    (hwn : ∀ t, 0 < t → t ≤ T → ∀ x, 0 ≤ w t x)
    (huc : HasContinuousSlices T u) (hwc : HasContinuousSlices T w)
    (hum : HasJointMeasurability u) (hwm : HasJointMeasurability w)
    (hd : ∀ t, 0 < t → t ≤ T → ∀ x, |u t x - w t x| ≤ d)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    |(∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1)
      - (∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1)|
      ≤ T * (CL * d) := by
  have _ := hT
  have _ := hun
  have _ := hwn
  set C_L_val := M * (p.a + p.b * M ^ p.α) with hCLval
  have hC_L_val_nn : 0 ≤ C_L_val :=
    mul_nonneg hM.le (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM.le _)))
  set r_u : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ T then logisticLifted p (u s) y else 0 with hru
  set r_w : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ T then logisticLifted p (w s) y else 0 with hrw
  have hVu_eq : (∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1)
      = ∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (r_u s) x.1 := by
    apply intervalIntegral.integral_congr_ae; apply Filter.Eventually.of_forall
    intro s hs; rw [Set.uIoc_of_le ht.le] at hs
    simp only [r_u, if_pos (And.intro hs.1 (hs.2.trans htT))]
  have hVw_eq : (∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1)
      = ∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (r_w s) x.1 := by
    apply intervalIntegral.integral_congr_ae; apply Filter.Eventually.of_forall
    intro s hs; rw [Set.uIoc_of_le ht.le] at hs
    simp only [r_w, if_pos (And.intro hs.1 (hs.2.trans htT))]
  rw [hVu_eq, hVw_eq]
  have hCLd_nn : 0 ≤ CL * d := mul_nonneg hCL_nn hd_nn
  -- per-slice source diff bound
  have hr_diff_bound : ∀ s y, |r_u s y - r_w s y| ≤ CL * d := by
    intro s y; simp only [r_u, r_w]
    split_ifs with h
    · unfold logisticLifted intervalDomainLift
        Chemotaxis.IntervalDomainExistence.intervalLogisticSource
      by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · simp only [dif_pos hy]
        have hu_s := hub s h.1 h.2 ⟨y, hy⟩
        have hw_s := hwb s h.1 h.2 ⟨y, hy⟩
        have hd_s := hd s h.1 h.2 ⟨y, hy⟩
        calc |u s ⟨y, hy⟩ * (p.a - p.b * (u s ⟨y, hy⟩) ^ p.α)
                - w s ⟨y, hy⟩ * (p.a - p.b * (w s ⟨y, hy⟩) ^ p.α)|
            ≤ CL * |u s ⟨y, hy⟩ - w s ⟨y, hy⟩| := hCL_lip _ _ hu_s hw_s
          _ ≤ CL * d := mul_le_mul_of_nonneg_left hd_s hCL_nn
      · simp only [dif_neg hy, sub_self, abs_zero]; exact hCLd_nn
    · simp only [sub_self, abs_zero]; exact hCLd_nn
  -- per-slice integrability of cutoff sources
  have hr_u_int : ∀ s, Integrable (r_u s) (intervalMeasure 1) := by
    intro s; simp only [r_u]; split_ifs with h
    · exact Chemotaxis.IntervalDuhamelIntegrability.logisticLifted_integrable_of_continuous
        p (hub s h.1 h.2) hM.le (huc s h.1 h.2)
    · exact integrable_zero ℝ ℝ (intervalMeasure 1)
  have hr_w_int : ∀ s, Integrable (r_w s) (intervalMeasure 1) := by
    intro s; simp only [r_w]; split_ifs with h
    · exact Chemotaxis.IntervalDuhamelIntegrability.logisticLifted_integrable_of_continuous
        p (hwb s h.1 h.2) hM.le (hwc s h.1 h.2)
    · exact integrable_zero ℝ ℝ (intervalMeasure 1)
  -- per-slice sup bounds
  have hr_u_bdd : ∀ s y, |r_u s y| ≤ C_L_val := by
    intro s y; simp only [r_u]; split_ifs with h
    · exact Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
        p hM (hub s h.1 h.2) y
    · simp only [abs_zero]; exact hC_L_val_nn
  have hr_w_bdd : ∀ s y, |r_w s y| ≤ C_L_val := by
    intro s y; simp only [r_w]; split_ifs with h
    · exact Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
        p hM (hwb s h.1 h.2) y
    · simp only [abs_zero]; exact hC_L_val_nn
  -- both legs IntervalIntegrable via joint measurability
  have hint_u : IntervalIntegrable
      (fun s => intervalFullSemigroupOperator (t - s) (r_u s) x.1) volume 0 t :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      ht (by
        change Measurable (fun q : ℝ × ℝ => r_u q.1 q.2)
        simp only [r_u]
        exact logisticLifted_time_cutoff_measurable_prime (T := T) hum)
      hC_L_val_nn hr_u_bdd x.1
  have hint_w : IntervalIntegrable
      (fun s => intervalFullSemigroupOperator (t - s) (r_w s) x.1) volume 0 t :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      ht (by
        change Measurable (fun q : ℝ × ℝ => r_w q.1 q.2)
        simp only [r_w]
        exact logisticLifted_time_cutoff_measurable_prime (T := T) hwm)
      hC_L_val_nn hr_w_bdd x.1
  rw [← intervalIntegral.integral_sub hint_u hint_w]
  have hptw : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
      |intervalFullSemigroupOperator (t - s) (r_u s) x.1
        - intervalFullSemigroupOperator (t - s) (r_w s) x.1| ≤ CL * d := by
    have hne : ∀ᵐ s ∂volume, s ≠ t := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]
      exact Real.volume_singleton
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hne] with s hs hs_mem
    have hst : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs_mem.2 hs)
    exact
      IntervalDuhamelIntegrability.intervalFullSemigroupOperator_diff_Linfty_of_integrable
      hst (hr_u_int s) (hr_w_int s) hC_L_val_nn (hr_u_bdd s) hC_L_val_nn
      (hr_w_bdd s) hCLd_nn (hr_diff_bound s) x.1
  calc |∫ s in (0:ℝ)..t, (intervalFullSemigroupOperator (t - s) (r_u s) x.1
          - intervalFullSemigroupOperator (t - s) (r_w s) x.1)|
      ≤ ∫ s in (0:ℝ)..t, |intervalFullSemigroupOperator (t - s) (r_u s) x.1
          - intervalFullSemigroupOperator (t - s) (r_w s) x.1| :=
        intervalIntegral.abs_integral_le_integral_abs ht.le
    _ ≤ ∫ s in (0:ℝ)..t, (CL * d) :=
        intervalIntegral.integral_mono_ae_restrict ht.le
          (hint_u.sub hint_w).abs intervalIntegrable_const hptw
    _ = t * (CL * d) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ T * (CL * d) := by gcongr
end Chemotaxis.IntervalConjugateLogisticDiffBall
end
end


