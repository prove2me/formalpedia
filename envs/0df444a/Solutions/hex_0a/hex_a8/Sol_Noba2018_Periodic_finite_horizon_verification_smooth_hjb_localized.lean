-- Prove2me | solution 1 for Noba2018.Periodic.finite_horizon_verification_smooth_hjb_localized
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:03:09.68133+00:00
-- url     : https://prove2.me/submissions/42813a41-63d0-437b-b47a-5299dbf9d242

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
import Theorems.hex_a3.hex_6b.Thm_Noba2018_Periodic_periodic_reserve_cadlag
import Theorems.hex_26.hex_e2.Thm_Noba2018_Periodic_closed_stopped_source_mesh_integral_tendsto
import Theorems.hex_f7.hex_aa.Thm_Noba2018_Periodic_periodic_expected_closed_stopped_ledger
import Theorems.hex_dd.hex_29.Thm_Noba2018_Periodic_expected_closed_stopped_drift_plus_clipped_gain_le_zero
import Theorems.hex_91.hex_5d.Thm_Noba2018_Periodic_periodic_closed_localized_budget_of_real_ledger
import Theorems.hex_e3.hex_04.Thm_Noba2018_Periodic_remove_upper_cap_from_closed_stopped_budget
import Theorems.hex_0e.hex_a1.Thm_Noba2018_Periodic_strict_ruin_stopping_time_of_adapted
import Theorems.hex_70.hex_50.Thm_Noba2018_Periodic_real_closed_observation_gain_compensation
import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_2b.hex_42.Thm_Noba2018_Periodic_policy_paid_adapted
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r x R : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hR : x < R)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hClockCont : ∀ᵐ ω ∂P, ∀ n, ContinuousAt (L.X · ω) (T n ω))
    (p : ℕ → Ω → ℝ) (hp : IsPolicy L x T p)
    (H : ℝ≥0) (hH : 0 < H)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (a : ℝ) (ha : 0 < a) (hzero : ∀ y ≤ -a, g y = 0)
    (hHJB : ∀ z ≥ 0, discountedGenerator L q g z+r*intervention g z ≤ 0) :
    let U := reserve L x T p
    let τ := ruin L x T p
    let σ := fun ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)
    (∫⁻ ω,
      (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ min (τ ω) (σ ω) then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*p n ω) else 0) +
      (if (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ ω then
        ENNReal.ofReal (Real.exp (-q*(H : ℝ))*g (U H ω)) else 0) ∂P) ≤
      ENNReal.ofReal (g x) := by
  dsimp only
  letI : IsProbabilityMeasure P := L.isProbability
  letI : 𝓕.IsRightContinuous := hL.2.1
  let U := reserve L x T p
  let V := fun t ω => Function.leftLim (U · ω) t
  let τ := ruin L x T p
  let σ := fun ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)
  let τR := fun ω => min (τ ω) (σ ω)
  let θ := fun ω => (min (H : ℝ≥0∞) (τR ω)).toNNReal
  let w := fun z => g (min z (R+1))
  let G := fun z => discountedGenerator L q g (max 0 (min z R))
  let A := available L x T p
  let E := fun ω => Real.exp (-q*(θ ω : ℝ))*w (U (θ ω) ω)
  let Terminal := fun ω => if (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ ω then
    Real.exp (-q*(H : ℝ))*g (U H ω) else 0
  let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
  let Drift := ∫ z : ℝ≥0×Ω,
    if z.1 ≤ θ z.2 then Real.exp (-q*(z.1 : ℝ))*G (V z.1 z.2) else 0 ∂(μ.prod P)
  have hObs := observation_measurability L hL r T hT
  have hpAdapt := policy_paid_adapted L hL x T p hp hObs.2.1
  have hUAdapt : Adapted 𝓕 U := fun t => (measurable_const.add (L.adapted t)).sub (hpAdapt t)
  have hU := periodic_reserve_joint_and_available_measurable L x T hT.2.1 p hp.1 hObs.1
  have hCad := periodic_reserve_cadlag L r x T hT p
  have hτ : IsStoppingTime 𝓕 τ :=
    strict_ruin_stopping_time_of_adapted 𝓕 U hUAdapt hCad.1
  have hσ : IsStoppingTime 𝓕 σ :=
    strict_upper_exit_stopping_time_of_adapted 𝓕 U hUAdapt hCad.1 R
  obtain ⟨hτR,hθ,hθH,hθAd,hθEq⟩ := finite_min_stop_clock_data 𝓕 τ σ hτ hσ H
  have hθGate (ω : Ω) (t : ℝ≥0) : t ≤ θ ω ↔ t ≤ H ∧ (t : ℝ≥0∞) ≤ τR ω := by
    rw [← ENNReal.coe_le_coe,hθEq,le_min_iff,ENNReal.coe_le_coe]
  have hBand (ω : Ω) := stopped_strict_band_path_bounds (U · ω) (V · ω) (hCad.2 ω) R
  have hBandStrict (ω : Ω) (t : ℝ≥0) (ht : t < θ ω) : U t ω ∈ Icc 0 R :=
    (hBand ω).1 t ((ENNReal.coe_lt_coe.2 ht).trans_le ((hθEq ω).trans_le (min_le_right _ _)))
  have hBandLeft (ω : Ω) (t : ℝ≥0) (ht : 0 < t) (h : t ≤ θ ω) : V t ω ∈ Icc 0 R :=
    (hBand ω).2 t ht ((hθGate ω t).1 h).2
  obtain ⟨hV,hAtArrival⟩ := reserve_left_limit_predictable L r x T hT p hpAdapt hClockCont
  have hFunded : ∀ᵐ ω ∂P, ∀ i, T i ω ≤ θ ω →
      0 ≤ A i ω ∧ A i ω ≤ R ∧ 0 ≤ p i ω ∧ p i ω ≤ A i ω := by
    filter_upwards [hp.2.1,hAtArrival] with ω hPol hEq
    intro i hi
    have hPos : 0 < T i ω := (hT.2.2.1 ω).1.trans_le
      ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le i))
    have heq : V (T i ω) ω = A i ω := hEq i
    have hBand' : A i ω ∈ Icc 0 R := by rw [← heq]; exact hBandLeft ω _ hPos hi
    exact ⟨hBand'.1,hBand'.2,(hPol i).1,((hPol i).2).trans_eq (max_eq_right hBand'.1)⟩
  have hGC : Continuous G := by
    apply continuousOn_univ.1
    exact (discounted_generator_continuous_on_smooth_local_band L q a R ha (hx.trans hR.le)
      g hg hzero).comp (continuous_const.max (continuous_id.min continuous_const)).continuousOn
      (fun z hz => ⟨le_max_left _ _, max_le (hx.trans hR.le) (min_le_right _ _)⟩)
  have hGeq (z : ℝ) (hz : z ∈ Icc 0 R) : G z = discountedGenerator L q g z := by
    simp [G,min_eq_left hz.2,max_eq_right hz.1]
  have hw : Continuous w := hg.continuous.comp (continuous_id.min continuous_const)
  obtain ⟨M,hM0,hM⟩ := continuous_capped_zero_left_bounded g hg.continuous (-a) (R+1) hzero
  have hSmall : ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) R,
      |Real.exp (-q*h) * (∫ η, w (z+L.X h.toNNReal η) ∂P) -
        w z - h*G z| ≤ h*ε := by
    intro ε hε
    filter_upwards [discounted_capped_transition_of_shift L q a R hq ha (hx.trans_lt hR)
      g hg hzero ε hε] with h hh z hz
    simpa only [w,min_eq_left (show z ≤ R+1 by linarith [hz.2]),hGeq z hz,neg_mul] using hh z hz
  have hLedger := periodic_expected_closed_stopped_ledger L r x q hq T hT p hpAdapt H hH
    θ hθ hθH R w G hw M hM hGC.continuousOn hGC.measurable hBandStrict V hCad.2 hθAd hSmall
  have hEM : Measurable E := by
    exact (measurable_const.mul (measurable_coe_nnreal_real.comp hθ)).exp.mul
      (hw.measurable.comp (hU.1.comp (hθ.prodMk measurable_id)))
  have hEI : Integrable E P := by
    refine Integrable.of_bound hEM.aestronglyMeasurable M ?_
    filter_upwards with ω
    have hh : Real.exp (-q*(θ ω : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (θ ω).2)
    unfold E
    rw [norm_mul, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hh (hM _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hE0 (ω : Ω) : 0 ≤ E ω := mul_nonneg (Real.exp_pos _).le (hg0 _)
  have hT0 (ω : Ω) : 0 ≤ Terminal ω := by
    unfold Terminal
    split
    · exact mul_nonneg (Real.exp_pos _).le (hg0 _)
    · exact le_rfl
  have hTerminal (ω : Ω) : Terminal ω ≤ E ω := by
    unfold Terminal
    by_cases h : (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ ω
    · have hlt : (H : ℝ≥0∞) < τR ω := lt_min h.1 h.2
      have hθH' : θ ω = H := ENNReal.coe_injective ((hθEq ω).trans (min_eq_left hlt.le))
      have hU' : U H ω ∈ Icc 0 R := (hBand ω).1 H hlt
      rw [if_pos h]
      simp only [E,hθH',w,min_eq_left (show U H ω ≤ R+1 by linarith [hU'.2]),le_refl]
    · rw [if_neg h]
      exact hE0 ω
  have hb := periodic_closed_localized_budget_of_real_ledger L r x q R hq (hx.trans hR.le)
    T hT p A hp.1 hU.2 θ hθ H hθH g hg.continuous M hM hFunded E Terminal hEI
    (ae_of_all _ hE0) (ae_of_all _ hTerminal) (ae_of_all _ hT0) Drift ?_ hLedger
  · have hTerm (ω : Ω) : ENNReal.ofReal (Terminal ω) =
        if (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ ω then
          ENNReal.ofReal (Real.exp (-q*(H : ℝ))*g (U H ω)) else 0 := by
      by_cases h : (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ ω <;> simp [Terminal,h]
    simpa only [hθGate,hTerm, min_eq_left (show x ≤ R+1 by linarith)] using hb
  · intro hBI
    obtain ⟨v,hv,_,hLeft,_,hP⟩ := hp.2.2
    have hPred := avram_wave3_04_strongAdapted_leftContinuous_predictable hv.stronglyAdapted hLeft
    have hvm := predictable_physical_product_measurable 𝓕 v hPred
    have hVm := predictable_physical_product_measurable 𝓕 V hV
    letI : IsFiniteMeasure μ := ⟨by
      simp [μ,Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
        Measure.restrict_apply,Real.volume_Ioc]⟩
    have hWin : ∀ᵐ z : ℝ≥0×Ω ∂μ.prod P, z.1 ∈ Ioc 0 H :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
        ((nnreal_physical_window_ae_closed_and_positive H).mono (fun t ht => ae_of_all _ fun _ => ht))
    have hGate : MeasurableSet {z : ℝ≥0×Ω | z.1 ≤ θ z.2} :=
      measurableSet_le measurable_fst (hθ.comp measurable_snd)
    have hDe : Measurable (fun z : ℝ≥0×Ω => Real.exp (-q*(z.1 : ℝ))) :=
      (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)).exp
    have hDm : AEStronglyMeasurable (fun z : ℝ≥0×Ω =>
        if z.1 ≤ θ z.2 then Real.exp (-q*(z.1 : ℝ))*G (V z.1 z.2) else 0) (μ.prod P) :=
      ((hDe.mul (hGC.measurable.comp hVm)).ite hGate measurable_const).aestronglyMeasurable
    let Clip := fun z : ℝ≥0×Ω => min (max 0 (v z.1 z.2)) (max 0 (V z.1 z.2))
    have hClip : Measurable Clip := (measurable_const.max hvm).min (measurable_const.max hVm)
    have hBm : AEStronglyMeasurable (fun z : ℝ≥0×Ω => if z.1 ≤ θ z.2 then
        max 0 (Real.exp (-q*(z.1 : ℝ))*(Clip z+g (V z.1 z.2-Clip z)-g (V z.1 z.2))) else 0)
        (μ.prod P) := ((measurable_const.max (hDe.mul
      ((hClip.add (hg.continuous.measurable.comp (hVm.sub hClip))).sub
        (hg.continuous.measurable.comp hVm)))).ite hGate measurable_const).aestronglyMeasurable
    have hTest := expected_closed_stopped_drift_plus_clipped_gain_le_zero (μ.prod P)
      θ V v q r R hq hT.1.le g G hg.continuous hGC.continuousOn
      (hWin.mono (fun z hz => hBandLeft z.2 z.1 hz.1))
      (fun u hu => by rw [hGeq u hu]; exact hHJB u hu.1) hDm hBm
    have hSame : ∀ᵐ ω ∂P, ∀ n, V (T n ω) ω = A n ω ∧ v (T n ω) ω = p n ω ∧
        0 ≤ p n ω ∧ p n ω ≤ max 0 (A n ω) := by
      filter_upwards [hAtArrival,hP,hp.2.1] with ω hAv hP' hPol
      exact fun n => ⟨hAv n,(hP' n).symm,(hPol n).1,(hPol n).2⟩
    have hComp := real_closed_observation_gain_compensation L r q T hT H τR hτR
      θ hθ hθEq V v hV hPred p A hSame g hg.continuous.measurable hBI hTest.2.1
    dsimp only at hComp hTest
    rw [hComp]
    exact hTest.2.2.2
