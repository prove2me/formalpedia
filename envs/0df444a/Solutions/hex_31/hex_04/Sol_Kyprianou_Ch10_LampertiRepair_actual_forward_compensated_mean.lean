-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:52:55.092917+00:00
-- url     : https://prove2.me/submissions/4af6f2fc-db78-4212-b9fc-61e444c83ba1

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_c3.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_forward_inverse_cannot_pass_strict_negative
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_d9.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_uniformly_bounded_clamped_martingale_limit_preserves_mean
import Theorems.hex_45.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_bounded_samples_clamped_history_has_martingale_law
import Theorems.hex_c0.hex_41.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_compensated_terminal_limit
import Theorems.hex_b3.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_actual_infinite_forward_inverse_forces_escape
import Theorems.hex_e1.hex_54.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_capped_compensated_bound
import Theorems.hex_18.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_driver_compensated_is_right_continuous
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hY : ∀ w, Measurable (fun t : Time => lampertiForward X kill w t))
    (x u q : Time) (hx : 0 < (x : ℝ)) (hq : 0 < (q : ℝ))
    (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing) :
    let F (z : Mass) := z.toReal * (expNegMass q z).toReal
    (∫ w, (expNegMass q (lampertiForward X kill w u)).toReal - Mechanism.psi T q *
      (∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s))) ∂X.law x)
      = Real.exp (-((q : ℝ)*(x : ℝ))) := by
  let P := X.law x
  letI : IsProbabilityMeasure P := X.probability x
  let θ (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
  let b (w : Ω) := min (θ w) (kill w)
  let L (t : Time) (w : Ω) :=
    if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
  let ψ := Mechanism.psi T q
  let M (t : Time) (w : Ω) := L t w - ψ *
    (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w)
  let G (z : Mass) := z.toReal * (expNegMass q z).toReal
  let Q (w : Ω) := (expNegMass q (lampertiForward X kill w u)).toReal - ψ *
    (∫ s in Ioc (0 : ℝ) (u : ℝ), G (lampertiForward X kill w (Real.toNNReal s)))
  change (∫ w, Q w ∂P) = _
  obtain ⟨F,_,_,hm,hr,_,hKill,hStop⟩ := Kyprianou.Ch10.LampertiRepair.actual_forward_driver_compensated_is_right_continuous X hX T kill hM hI hK x hExp q
  have hb : IsStoppingTime F.rightCont b := (hStop u).min hKill
  obtain ⟨W,hW,_,hWEq,hPast⟩ := Kyprianou.Ch10.LampertiRepair.bounded_samples_clamped_history_has_martingale_law P F.rightCont M hm hr b hb
  have hHistory (a d : Time) (had : a ≤ d) : (∫ w, W a w ∂P) = ∫ w, W d w ∂P := by
    simpa only [Measure.restrict_univ] using hPast a d had Set.univ MeasurableSet.univ
  have hStart : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one ((X.coordinate_measurable 0) (measurableSet_singleton (x : ℝ)))).mpr
      (X.initial x)
  have hj := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w t => hX.1 w t)
  have hme (w : Ω) : Measurable (fun t : Time => X.path t w) :=
    hj.comp (measurable_id.prodMk measurable_const)
  let C := 1 + |ψ| * ((q : ℝ)⁻¹*(u : ℝ))
  have hBound : ∀ᵐ w ∂P, ∀ t : Time, (t : Mass) ≤ b w → ‖M t w‖ ≤ C := by
    filter_upwards [hStart] with w hw
    intro t ht
    simpa only [Real.norm_eq_abs] using Kyprianou.Ch10.LampertiRepair.actual_forward_capped_compensated_bound X hX w
      (show 0 ≤ X.path 0 w by rw [hw]; exact x.coe_nonneg)
      (hme w) (kill w) u t q hq ψ (ht.trans (min_le_left _ _))
  have hEsc := Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_inverse_forces_escape X hX T kill hM hI hK x u q hExp hq
  have hLim : ∀ᵐ w ∂P, Tendsto (fun t : Time => M (min (t : Mass) (b w)).toNNReal w)
      atTop (𝓝 (Q w)) := by
    filter_upwards [hStart,hEsc] with w h₁ h₂
    exact Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_terminal_limit X w kill (hme w) (hY w) (hX.1 w)
      (show 0 < X.path 0 w by rwa [h₁]) u q hq ψ
      (Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative (fun t => X.path t w) (hX.1 w) u)
      (fun t ht => Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse (fun r z => Clock.positiveReciprocal (X.path r z)) w (u : Mass) t ht)
      h₂
  rw [Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_limit_preserves_mean P F.rightCont M W b hW hHistory hWEq C hBound Q hLim]
  have hKill0 : ∀ᵐ w ∂P, (0 : Mass) < kill w := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hM)).mpr
    simpa using hExp 0
  have hZero : M 0 =ᵐ[P] fun _ => Real.exp (-((q : ℝ)*(x : ℝ))) := by
    filter_upwards [hKill0,hStart] with w hk hw
    simp [M,L,hk,hw]
  rw [integral_congr_ae hZero,integral_const]
  simp
