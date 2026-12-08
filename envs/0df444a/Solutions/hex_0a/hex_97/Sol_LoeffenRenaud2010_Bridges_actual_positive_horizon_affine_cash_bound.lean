-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_positive_horizon_affine_cash_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:27:08.131053+00:00
-- url     : https://prove2.me/submissions/1963058e-e416-43f9-8b13-63b8c0931198

import Theorems.hex_b7.hex_c4.Thm_LoeffenRenaud2010_Bridges_actual_terminal_measurable
import Theorems.hex_05.hex_04.Thm_LoeffenRenaud2010_Bridges_actual_upper_cap_stopped_clock_exhaustion
import Theorems.hex_c8.hex_9c.Thm_LoeffenRenaud2010_Bridges_actual_bounded_stopping_affine_with_lower_payoff
import Theorems.hex_45.hex_a4.Thm_LoeffenRenaud2010_Bridges_actual_stopped_terminal_lower_envelope
import Theorems.hex_50.hex_30.Thm_LoeffenRenaud2010_Bridges_actual_stopped_cash_bound_running_sup
import Theorems.hex_80.hex_1f.Thm_LoeffenRenaud2010_Bridges_actual_running_sup_exp_integrable
import Theorems.hex_9a.hex_c3.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_terminal_integrable
import Theorems.hex_94.hex_70.Thm_LoeffenRenaud2010_Bridges_cash_at_ruin_or_horizon_equals
import Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits
import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (w : ℝ → ℝ)
    (L : ℝ) (hL : 0 < L) (hC2 : ContDiff ℝ 2 w)
    (hN : ∀ x ≤ -L, w x = S+K*x)
    (hA : ∀ x, S+K*x ≤ w x)
    (hG : ∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x)
    (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D) (T : ℝ≥0) (hT : 0 < T) :
    ((∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T:ℝ),
      ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω) ∂P) : EReal) +
    (fun r : ℝ => (r : EReal))
      ((∫ ω, ({z | ruinTime X x D z ≤ (T:ℝ≥0∞)} : Set Ω).indicator
           (LoeffenRenaud2010.discountedTerminal X q x S K D) ω ∂P) -
         |S| * Real.exp (-(q*(T:ℝ)))) ≤ (w x : EReal) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let τ := ruinTime X x D
  let Z := LoeffenRenaud2010.discountedTerminal X q x S K D
  let s := fun (k : ℕ) a =>
    (min (min (τ a) (twoSidedExitUpTime X ((k:ℝ)+1) a)) (T:ℝ≥0∞)).toNNReal
  let sInfClock := fun a => (min (τ a) (T:ℝ≥0∞)).toNNReal
  let A := fun (t : Ω → ℝ≥0) (a : Ω) =>
    ∫⁻ z in paymentTimes (τ a) ∩ {z | z < (t a:ℝ) ∨ z=0},
      ENNReal.ofReal (Real.exp (-(q*z))) ∂(dividendMeasure D a)
  let C := fun (k : ℕ) a => (A (s k) a).toReal
  let CInfCash := fun a => (A sInfClock a).toReal
  let R := fun (k : ℕ) a => if (s k a:ℝ≥0∞)=τ a then Z a else -|S| * Real.exp (-q*(s k a:ℝ))
  let RInfTerm := fun a => if (sInfClock a:ℝ≥0∞)=τ a then Z a else -|S| * Real.exp (-q*(sInfClock a:ℝ))
  obtain ⟨hStop,hS,hPre,hEvent⟩ :=
    LoeffenRenaud2010.Bridges.actual_upper_cap_stopped_clock_exhaustion X D hD.1.1 x T hT
  have hZm := LoeffenRenaud2010.Bridges.actual_finite_mean_terminal_integrable X q x S K hq hx hm D hD
  have hτm := ruinTime_measurable X x D hD.1.1
  obtain ⟨_,hM⟩ := LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
    X.ν 1 zero_lt_one le_rfl X.ν_integrable hm
  have hRint (k : ℕ) : Integrable (R k) P := by
    have hsM : Measurable (s k) := by
      apply measurable_of_Iic
      intro t
      change MeasurableSet {w | s k w ≤ t}
      exact 𝓕.le t _ (by simpa only [WithTop.coe_le_coe] using (hStop k).measurableSet_le t)
    have hMeas : AEStronglyMeasurable (R k) P := by
      apply Measurable.aestronglyMeasurable
      apply Measurable.ite (measurableSet_eq_fun
        (ENNReal.continuous_coe.measurable.comp hsM) hτm)
      · exact LoeffenRenaud2010.Bridges.actual_terminal_measurable X q x S K D hD.1.1
      · fun_prop
    refine (hZm.abs.add (integrable_const |S|)).mono' hMeas ?_
    refine ae_of_all _ (fun a => ?_)
    dsimp [R]
    by_cases ha : (s k a:ℝ≥0∞)=τ a
    · rw [if_pos ha]
      exact le_add_of_nonneg_right (abs_nonneg S)
    · rw [if_neg ha,abs_mul,abs_neg,abs_abs,abs_of_nonneg (Real.exp_nonneg _)]
      have hh : Real.exp (-q*(s k a:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (NNReal.coe_nonneg _))
      exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hBud (k : ℕ) : Integrable (C k) P ∧
      (∫ a, C k a ∂P)+(∫ a, R k a ∂P) ≤ w x := by
    exact LoeffenRenaud2010.Bridges.actual_bounded_stopping_affine_with_lower_payoff
      X hcomplete q x (x+(k:ℝ)+1) S K L hq hx (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hK.le hL hM w hC2 hN
      (fun z hz => hG z hz.1) D hD T hT (s k) (hStop k)
      (fun a => (hS k a).1) (fun a => (hS k a).2.1) (hPre k) (R k) (hRint k)
      (ae_of_all _ fun a => LoeffenRenaud2010.Bridges.actual_stopped_terminal_lower_envelope
        X D q S K hq.le hK.le w hA x hD a T (s k a) (hS k a).1
          (hS k a).2.1 (hS k a).2.2)
  let H := fun a => x+runningSup X T a
  have hH : Integrable H P := by
    have hE := LoeffenRenaud2010.Bridges.actual_running_sup_exp_integrable X 1 zero_le_one T
    refine ((integrable_const x).add hE).mono' ?_ ?_
    · have hM := levy_runningSup_joint_time_path_measurable X
      exact (measurable_const.add (hM.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · refine ae_of_all _ (fun a => ?_)
      have hnon : 0 ≤ runningSup X T a := by
        have h := runningSup_monotone_and_path_le X a
        simpa [X.X_zero] using (h.2 0).trans (h.1 (show (0:ℝ≥0)≤T from zero_le))
      rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hx hnon)]
      change x + runningSup X T a ≤ x + Real.exp (1 * runningSup X T a)
      rw [one_mul]
      linarith [Real.add_one_le_exp (runningSup X T a)]
  have hCB (t : Ω → ℝ≥0) (ht : ∀ a, t a ≤ T)
      (htτ : ∀ a, (t a:ℝ≥0∞)≤τ a) (a : Ω) : A t a ≤ ENNReal.ofReal (H a) :=
    LoeffenRenaud2010.Bridges.actual_stopped_cash_bound_running_sup X D x q hx hq.le hD.1 a (t a) T (ht a) (htτ a)
  have hCbound (k : ℕ) (a : Ω) : ‖C k a‖ ≤ H a := by
    have hb := hCB (s k) (fun a => (hS k a).1) (fun a => (hS k a).2.1) a
    have h₀ : 0 ≤ H a := by
      have H' := runningSup_monotone_and_path_le X a
      have H₀ := (H'.2 0).trans (H'.1 (show (0:ℝ≥0)≤T from zero_le))
      rw [X.X_zero] at H₀
      exact add_nonneg hx H₀
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa [C,ENNReal.toReal_ofReal h₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  obtain ⟨hCashLimitI,_,hCL⟩ := LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits P
    C CInfCash H hH (fun k => (hBud k).1.aestronglyMeasurable)
      (fun k => ae_of_all _ (hCbound k)) (ae_of_all _ fun a =>
        tendsto_const_nhds.congr' ((hEvent a).mono fun k hk => by
          change s k a = sInfClock a at hk
          change (A sInfClock a).toReal = (A (s k) a).toReal
          dsimp only [A]
          rw [hk]))
  have hRB (k : ℕ) (a : Ω) : ‖R k a‖ ≤ |Z a|+|S| := by
    by_cases ha : (s k a:ℝ≥0∞)=τ a
    · simp [R,ha,Real.norm_eq_abs]
    · rw [show R k a= -|S| * Real.exp (-q*(s k a:ℝ)) from if_neg ha,
        Real.norm_eq_abs,abs_mul,abs_neg,abs_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (NNReal.coe_nonneg _)))).trans
        (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨hTermLimitI,_,hRL⟩ := LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits P
    R RInfTerm (fun a => |Z a|+|S|) (hZm.abs.add (integrable_const _))
      (fun k => (hRint k).aestronglyMeasurable) (fun k => ae_of_all _ (hRB k))
      (ae_of_all _ fun a => tendsto_const_nhds.congr' ((hEvent a).mono fun k hk => by
        change s k a = sInfClock a at hk
        dsimp only [R,RInfTerm]
        rw [hk]))
  have hE := le_of_tendsto' (hCL.add hRL) (fun k => (hBud k).2)
  have hLower : (∫ a, ({w | τ w≤(T:ℝ≥0∞)}:Set Ω).indicator Z a ∂P)-
        |S| * Real.exp (-(q*(T:ℝ))) ≤ ∫ a, RInfTerm a ∂P := by
    have hmA : MeasurableSet {w | τ w≤(T:ℝ≥0∞)} := measurableSet_le hτm measurable_const
    have HH : (∫ a, ({w | τ w≤(T:ℝ≥0∞)}:Set Ω).indicator Z a-|S| * Real.exp (-(q*(T:ℝ))) ∂P) ≤
        ∫ a, RInfTerm a ∂P := by
      apply integral_mono ((hZm.indicator hmA).sub (integrable_const _)) hTermLimitI
      intro a
      have he : (sInfClock a:ℝ≥0∞)=min (τ a) (T:ℝ≥0∞) :=
        ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
      change ({w | τ w≤(T:ℝ≥0∞)}:Set Ω).indicator Z a - |S| * Real.exp (-(q*(T:ℝ))) ≤ RInfTerm a
      by_cases hah : τ a≤(T:ℝ≥0∞)
      · have hh : (sInfClock a:ℝ≥0∞)=τ a := he.trans (min_eq_left hah)
        rw [show RInfTerm a=Z a from if_pos hh,indicator_of_mem (show a ∈ {w | τ w≤(T:ℝ≥0∞)} from hah)]
        exact sub_le_self _ (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      · have ht : sInfClock a=T := by
          apply ENNReal.coe_injective
          exact he.trans (min_eq_right (not_le.mp hah).le)
        have hne : (sInfClock a:ℝ≥0∞) ≠ τ a := by
          rw [ht]
          exact ne_of_lt (not_le.mp hah)
        rw [show RInfTerm a = -|S| * Real.exp (-q*(sInfClock a:ℝ)) from if_neg hne,
          ht,indicator_of_notMem (show a ∉ {w | τ w≤(T:ℝ≥0∞)} from hah),zero_sub]
        simp only [neg_mul, le_refl]
    rw [integral_sub (hZm.indicator hmA) (integrable_const _)] at HH
    simpa only [integral_const,probReal_univ,one_smul] using HH
  have htS (a : Ω) : sInfClock a≤T :=
    (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq (ENNReal.toNNReal_coe T)
  have htR (a : Ω) : (sInfClock a:ℝ≥0∞) ≤ τ a :=
    ENNReal.coe_toNNReal_le_self.trans (min_le_left _ _)
  have hAfinite (a : Ω) : A sInfClock a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCB sInfClock htS htR a)
  have hCn (a : Ω) : 0 ≤ CInfCash a := ENNReal.toReal_nonneg
  have hEq : (∫⁻ a, A sInfClock a ∂P) = ENNReal.ofReal (∫ a, CInfCash a ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hCashLimitI (ae_of_all _ hCn)]
    exact lintegral_congr (fun a => (ENNReal.ofReal_toReal (hAfinite a)).symm)
  have hreg (a : Ω) : A sInfClock a = ∫⁻ z in paymentTimes (τ a) ∩ Iio (T:ℝ),
        ENNReal.ofReal (Real.exp (-(q*z))) ∂(dividendMeasure D a) := by
    dsimp only [A,sInfClock]
    rw [LoeffenRenaud2010.Bridges.cash_at_ruin_or_horizon_equals (τ a) T hT]
  have hCashEq : (∫⁻ a, ∫⁻ z in paymentTimes (τ a) ∩ Iio (T:ℝ),
        ENNReal.ofReal (Real.exp (-(q*z))) ∂(dividendMeasure D a) ∂P) =
      ENNReal.ofReal (∫ a, CInfCash a ∂P) :=
    (lintegral_congr (fun a => (hreg a).symm)).trans hEq
  change ((∫⁻ a, ∫⁻ z in paymentTimes (τ a) ∩ Iio (T:ℝ),
    ENNReal.ofReal (Real.exp (-(q*z))) ∂(dividendMeasure D a) ∂P) : EReal) +
    (fun r : ℝ => (r:EReal)) ((∫ a, ({w | τ w≤(T:ℝ≥0∞)}:Set Ω).indicator Z a ∂P)-
      |S| * Real.exp (-(q*(T:ℝ)))) ≤ (w x:EReal)
  rw [hCashEq,← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg hCn)]
  push_cast
  change ((↑(∫ a, CInfCash a ∂P) : EReal) +
    (↑((∫ a, ({w | τ w≤(T:ℝ≥0∞)}:Set Ω).indicator Z a ∂P)-
      |S| * Real.exp (-(q*(T:ℝ)))) : EReal)) ≤ (w x:EReal)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith
