-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_driver_compensated_is_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:24:31.167386+00:00
-- url     : https://prove2.me/submissions/25de244a-016f-4564-b4fa-5c25cd365747

import Theorems.hex_90.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_locally_integrable_positive_time_primitive_continuous
import Theorems.hex_e4.hex_2e.Thm_Kyprianou_Ch10_LampertiRepair_exponential_history_multiplier_gives_compensated_integral
import Theorems.hex_c9.hex_95.Thm_Kyprianou_Ch10_LampertiRepair_exponential_compensated_process_is_martingale
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_ec.hex_6f.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_exponential_right_continuous
import Theorems.hex_02.hex_d8.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_common_driver_history
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (q : Time) :
    let V (t : Time) (w : Ω) : ℝ × ℝ :=
      (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
    let L (t : Time) (w : Ω) : ℝ :=
      if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
    ∃ F : Filtration Time m,
      (∀ s, F s = MeasurableSpace.comap
        (fun w (r : {a : Time // a ≤ s}) => V r.1 w) inferInstance) ∧
      (∀ t, Integrable (L t) (X.law x)) ∧
      Martingale (fun (t : Time) w => L t w - Mechanism.psi T q *
        (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w)) F.rightCont (X.law x) ∧
      (∀ᵐ w ∂X.law x, ∀ t : Time, ContinuousWithinAt
        (fun s : Time => L s w - Mechanism.psi T q *
          (∫ r in Ioc (0 : ℝ) (s : ℝ), L (Real.toNNReal r) w)) (Ici t) t) ∧
      IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) ∧
      IsStoppingTime F.rightCont kill ∧
      ∀ u : Mass, IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by
  let L (t : Time) (w : Ω) : ℝ :=
    if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
  let ψ := Mechanism.psi T q
  let M := fun (t : Time) w => Real.exp (-((t : ℝ)*ψ)) * L t w
  let P := X.law x
  letI : IsProbabilityMeasure P := X.probability x
  obtain ⟨F,hF,hI0,mart,hNeg,hKill,hInv⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_forward_common_driver_history X hX T kill hM hI hK x hExp q
  have hMart : Martingale M F.rightCont P := mart
  have hScale (t : Time) :
      L t = fun w => Real.exp ((t : ℝ)*ψ) * M t w := by
    funext w
    simp only [M,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have hAdapt (t : Time) : Measurable[F.rightCont t] (L t) := by
    rw [hScale t]
    exact measurable_const.mul (hMart.stronglyMeasurable t).measurable
  have hNon (t : Time) (w : Ω) : 0 ≤ L t w := by unfold L; split_ifs <;> positivity
  have hR (w : Ω) (r : Time) : ContinuousWithinAt (fun t => L t w) (Ici r) r := by
    simpa [L] using (Kyprianou.Ch10.LampertiRepair.actual_killed_exponential_right_continuous X.path (fun w r => hX.1 w r) kill q 0 w r)
  have hNm (t : Time) : Measurable (L t) := (hAdapt t).mono (F.rightCont.le t) le_rfl
  have hj : Measurable (fun z : Time × Ω => L z.1 z.2) := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation L hNm hR
  have hj' : Measurable (fun z : ℝ × Ω => L (Real.toNNReal z.1) z.2) :=
    hj.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hStep (s t : Time) (hst : s ≤ t) (A : Set Ω)
      (hA : MeasurableSet[F.rightCont s] A) :
      (∫ w in A, L t w ∂P) = Real.exp (((t : ℝ)-(s : ℝ))*ψ) * ∫ w in A, L s w ∂P := by
    have H (r : Time) : (∫ w in A, L r w ∂P) =
        Real.exp ((r : ℝ)*ψ) * ∫ w in A, M r w ∂P := by
      exact (congrArg (fun f : Ω → ℝ => ∫ w in A, f w ∂P) (hScale r)).trans
        (integral_const_mul _ _)
    calc
      (∫ w in A, L t w ∂P) = Real.exp ((t : ℝ)*ψ) * ∫ w in A, M t w ∂P := H t
      _ = Real.exp ((t : ℝ)*ψ) * ∫ w in A, M s w ∂P := by rw [hMart.setIntegral_eq hst hA]
      _ = Real.exp (((t : ℝ)-(s : ℝ))*ψ) *
          (Real.exp ((s : ℝ)*ψ) * ∫ w in A, M s w ∂P) := by
        rw [← mul_assoc,← Real.exp_add]
        congr 2
        ring
      _ = _ := congrArg (fun a => Real.exp (((t : ℝ)-(s : ℝ))*ψ)*a) (H s).symm
  have hLocal : ∀ᵐ w ∂P, ∀ n : ℕ, IntegrableOn (fun r : ℝ => L (Real.toNNReal r) w)
      (Ioc (0 : ℝ) (n : ℝ)) := by
    refine ae_all_iff.mpr fun n => ?_
    have H := (Kyprianou.Ch10.LampertiRepair.exponential_history_multiplier_gives_compensated_integral P F.rightCont L ψ hNon hI0 hj' hStep
      0 (n : Time) (show (0 : Time) ≤ (n : Time) from zero_le) Set.univ MeasurableSet.univ).1
    simpa only [Measure.restrict_univ,NNReal.coe_natCast,NNReal.coe_zero] using H
  have hRight : ∀ᵐ w ∂P, ∀ t : Time, ContinuousWithinAt
      (fun s : Time => L s w - ψ * (∫ r in Ioc (0 : ℝ) (s : ℝ), L (Real.toNNReal r) w))
      (Ici t) t := by
    filter_upwards [hLocal] with w hw
    intro t
    have H := Kyprianou.Ch10.LampertiRepair.locally_integrable_positive_time_primitive_continuous (fun r : ℝ => L (Real.toNNReal r) w) hw
    exact (hR w t).sub (continuousWithinAt_const.mul H.continuousWithinAt)
  exact ⟨F,hF,hI0,Kyprianou.Ch10.LampertiRepair.exponential_compensated_process_is_martingale P F.rightCont L ψ hNon hI0 hAdapt hR hj' hStep,hRight,hNeg,hKill,hInv⟩
