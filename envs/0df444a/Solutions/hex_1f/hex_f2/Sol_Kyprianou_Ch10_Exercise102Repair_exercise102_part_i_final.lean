-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.exercise102_part_i_final
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:15:11.163658+00:00
-- url     : https://prove2.me/submissions/524378c8-6c3c-423f-a137-1f3d1f818b4e

import Definitions.hex_71.hex_e4.Def_Kyprianou_Ch10_Exercise102SolutionV3
import Theorems.hex_b8.hex_35.Thm_Kyprianou_Ch10_Grey_positive_right_inverse_has_finite_positive_root
import Theorems.hex_c4.hex_8b.Thm_Kyprianou_Ch10_Bridges_actual_reflected_levy_model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_43.hex_90.Thm_AvramDividend_Classical_levy_exponential_real_clock_extrema_drawdown_measurable
import Theorems.hex_39.hex_37.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_P_exp_clock_sup_drawdown_indepFun
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_87.hex_dd.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_discount_at_product_clock
import Theorems.hex_75.hex_78.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_clock_survival_is_maximum_below
import Theorems.hex_65.hex_a1.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_drawdown_given_clock_law
import Theorems.hex_a0.hex_f5.Thm_Kyprianou_Ch10_Exercise102Repair_independent_exponential_rectangle_reward

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (runningSup)
set_option autoImplicit false

theorem solution : Kyprianou.Ch10.Exercise102SolutionV3.Exercise102IV2 := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro X T hX hL hk _hs hg x q hx hq C e f hC hExp hI he hf _hCompact
  let P := X.law (x : ℝ)
  let Pq := P.prod (expMeasure (q : ℝ))
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  letI : IsProbabilityMeasure P := X.probability _
  letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hqr
  obtain ⟨r,hr,hRoot,hInv⟩ :=
    Kyprianou.Ch10.Grey.positive_right_inverse_has_finite_positive_root T hk hg q hq
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨F,R,_,hR,hPsi⟩ := Kyprianou.Ch10.Bridges.actual_reflected_levy_model X T hX hL hk (x : ℝ)
  let M (p : Ω × ℝ) := AvramDividend.Classical.runningSup R p.2.toNNReal p.1
  let D (p : Ω × ℝ) := M p-R.X p.2.toNNReal p.1
  let μ := P.map (runningSup X x e)
  let bfun (u : ℝ) : Mass := (f (Real.toNNReal u) : Mass)
  have hbf : Measurable bfun := ENNReal.continuous_coe.measurable.comp
    (hf.measurable.comp continuous_real_toNNReal.measurable)
  let g (u : ℝ) : Mass := ENNReal.ofReal (u/(x : ℝ)) * bfun u
  have hg' : Measurable g := (ENNReal.measurable_ofReal.comp (measurable_id.div_const _)).mul hbf
  let S : Set (Ω × ℝ) := {p | (p.2.toNNReal : Mass) < Levy.firstStrictNegative X.path p.1}
  let U (p : Ω × ℝ) := X.path p.2.toNNReal p.1
  let H := fun t : ℝ => ∫⁻ w, bfun (X.path (Real.toNNReal t) w) ∂C.tilted
  let J := ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-((q : ℝ)*t))) * H t ∂volume
  have hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path
      X.coordinate_measurable hX.1
  have hClock := Kyprianou.Ch10.Exercise102Repair.conditioned_discount_at_product_clock X hX hJ x (q : ℝ) hqr C hC bfun hbf
  change (∫⁻ p, S.indicator (fun p => g (U p)) p ∂Pq) =
    ∫⁻ t in Ici (0 : ℝ), (ENNReal.ofReal (q : ℝ)*ENNReal.ofReal (Real.exp (-((q : ℝ)*t)))) * H t at hClock
  simp_rw [mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hClock
  have hRootR : R.ψ (r : ℝ) = (q : ℝ) := (hPsi r).trans hRoot
  obtain ⟨hMl,hAlive⟩ := Kyprianou.Ch10.Exercise102Repair.reflected_clock_survival_is_maximum_below X hX x hx R hR (q : ℝ)
    (r : ℝ) hqr hrr hRootR
  have hMeas := AvramDividend.Classical.levy_exponential_real_clock_extrema_drawdown_measurable R
  have hM : Measurable M := hMeas.fst.fst
  have hD : Measurable D := hMeas.snd
  have hInd : IndepFun M D Pq :=
    AvramDividend.Classical.avram_ws01e_bt_new_original_P_exp_clock_sup_drawdown_indepFun R _ hqr
  have hDM : Pq.map (ENNReal.ofReal ∘ D) = μ := Kyprianou.Ch10.Exercise102Repair.reflected_drawdown_given_clock_law X hX x q hq R hR e he hExp hI
  have h0 : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable _ (measurableSet_singleton _))).mpr (X.initial _)
  have hInit : ∀ᵐ p : Ω × ℝ ∂Pq, X.path 0 p.1 = (x : ℝ) := Measure.quasiMeasurePreserving_fst.ae h0
  have hG : S.indicator (fun p => g (U p)) =ᵐ[Pq]
      {p | M p < (x : ℝ)}.indicator (fun p => g ((x : ℝ)+D p-M p)) := by
    filter_upwards [hAlive,hInit] with p ha hP
    have heq : U p = (x : ℝ)+D p-M p := by
      dsimp [U,D]
      rw [hR,hP]
      ring
    change p ∈ S ↔ p ∈ {p | M p < (x : ℝ)} at ha
    by_cases h : p ∈ S
    · simp [indicator_of_mem h,indicator_of_mem (ha.mp h),heq]
    · simp [indicator_of_notMem h,indicator_of_notMem (fun hh => h (ha.mpr hh))]
  rw [lintegral_congr_ae hG] at hClock
  have hRect := Kyprianou.Ch10.Exercise102Repair.independent_exponential_rectangle_reward Pq M D hM hD hInd (r : ℝ) hrr hMl (x : ℝ) g hg'
  rw [hClock] at hRect
  let B (b : ℝ) : Mass := ∫⁻ z : Mass,
    bfun ((x : ℝ)+z.toReal-b) * ENNReal.ofReal ((x : ℝ)+z.toReal-b) ∂μ
  let K := ∫⁻ b in Ioc (0 : ℝ) (x : ℝ), ENNReal.ofReal (Real.exp (-((r : ℝ)*b))) * B b ∂volume
  have hInner (b : ℝ) : (∫⁻ d, g ((x : ℝ)+d-b) ∂Pq.map D) =
      ENNReal.ofReal (1/(x : ℝ))*B b := by
    let ψ (z : Mass) : Mass := bfun ((x : ℝ)+z.toReal-b) * ENNReal.ofReal ((x : ℝ)+z.toReal-b)
    have hBs : (fun z : Mass => (x : ℝ)+z.toReal-b) =
        (fun v : ℝ => (x : ℝ)+v-b) ∘ ENNReal.toReal := rfl
    have hψ : Measurable ψ := by
      have hh : Measurable (fun z : Mass => (x : ℝ)+z.toReal-b) :=
        (measurable_const.add ENNReal.measurable_toReal).sub_const _
      exact (hbf.comp hh).mul (ENNReal.measurable_ofReal.comp hh)
    have hm : μ = (Pq.map D).map ENNReal.ofReal :=
      hDM.symm.trans (Measure.map_map ENNReal.measurable_ofReal hD).symm
    change _ = _ * (∫⁻ z, ψ z ∂μ)
    rw [hm,lintegral_map hψ ENNReal.measurable_ofReal,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hPos : ∀ᵐ d ∂Pq.map D, 0 ≤ d :=
      (ae_map_iff hD.aemeasurable measurableSet_Ici).mpr (Eventually.of_forall fun p =>
        sub_nonneg.mpr ((AvramDividend.Classical.runningSup_monotone_and_path_le R p.1).2 p.2.toNNReal))
    filter_upwards [hPos] with d hd
    simp only [ψ,ENNReal.toReal_ofReal hd,g]
    rw [show ((x : ℝ)+d-b)/(x : ℝ) = (1/(x : ℝ))*((x : ℝ)+d-b) by ring,
      ENNReal.ofReal_mul (one_div_nonneg.mpr x.coe_nonneg)]
    ac_rfl
  simp_rw [hInner] at hRect
  have hK : ENNReal.ofReal (q : ℝ) * J = (ENNReal.ofReal (r : ℝ)*ENNReal.ofReal (1/(x : ℝ)))*K := by
    rw [hRect]
    simp_rw [show ∀ b : ℝ, (ENNReal.ofReal (r : ℝ)*ENNReal.ofReal (Real.exp (-((r : ℝ)*b)))) *
      (ENNReal.ofReal (1/(x : ℝ))*B b) =
      (ENNReal.ofReal (r : ℝ)*ENNReal.ofReal (1/(x : ℝ))) *
        (ENNReal.ofReal (Real.exp (-((r : ℝ)*b)))*B b) by intro; ac_rfl]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  have heq : ENNReal.ofReal (r : ℝ)*ENNReal.ofReal (1/(x : ℝ)) =
      ENNReal.ofReal (q : ℝ)*ENNReal.ofReal ((r : ℝ)/((q : ℝ)*(x : ℝ))) := by
    rw [← ENNReal.ofReal_mul hrr.le,← ENNReal.ofReal_mul hqr.le]
    congr 1
    field_simp
  rw [heq,mul_assoc] at hK
  have hOut : J = ENNReal.ofReal ((r : ℝ)/((q : ℝ)*(x : ℝ)))*K :=
    (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hqr).ne' ENNReal.ofReal_ne_top).mp hK
  rw [hInv,ENNReal.coe_toReal]
  simpa only [J,H,K,B,bfun] using hOut
