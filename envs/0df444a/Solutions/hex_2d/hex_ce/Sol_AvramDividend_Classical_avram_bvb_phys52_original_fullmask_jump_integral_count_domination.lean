-- Prove2me | solution 1 for AvramDividend.Classical.avram_bvb_phys52_original_fullmask_jump_integral_count_domination
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-10T15:54:31.069673+00:00
-- url     : https://prove2.me/submissions/6d614e60-affb-40dc-8fe1-e7ee875e9c0d

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_cf.hex_0d.Thm_AvramDividend_Classical_avram_bvb_phys53_original_discounted_negative_mark_uniform_bound
import Theorems.hex_aa.hex_4b.Thm_AvramDividend_Classical_avram_bvb_phys54_supported_integral_norm_le_count
import Theorems.hex_5c.hex_b1.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_intrinsic_marked_count_measurable
import Theorems.hex_c7.hex_81.Thm_AvramDividend_Classical_avram_wave7_01_bv_finite_activity_all_start_actual_negative_predictable_rectangle
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hFinite : C ≠ ⊤)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 < T)
    (hActivity : X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let U : ℝ≥0 → Ω → ℝ := fun t ω => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
    let H : ℕ → (ℝ≥0 × Ω) × ℝ → ℝ := fun n p =>
      if 0 < p.1.1 ∧ (p.1.1 : ℝ) < T - δ n ∧
         (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 ∧
         0 ≤ U p.1.1 p.1.2 ∧ ENNReal.ofReal (U p.1.1 p.1.2) ≤ C ∧ p.2 < 0 then
        Real.exp (-(q * (p.1.1 : ℝ))) *
          (w (U p.1.1 p.1.2 + p.2) - w (U p.1.1 p.1.2)) else 0
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω -
        Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
        (fun t : ℝ≥0 => (t, X.X t ω -
          Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
    let J : ℕ → Ω → ℝ := fun n ω =>
      ∫ p, H n ((p.1, ω), p.2) ∂(NX ω)
    let N : Ω → ℝ := fun ω =>
      ((NX ω) (Ioc (0 : ℝ≥0) (Real.toNNReal T) ×ˢ Iio (0 : ℝ))).toReal
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ᵐ ω ∂P, ‖J n ω‖ ≤ K * N ω := by
  intro δ U H NX J N
  letI : IsProbabilityMeasure P := X.isProbability
  let S : Set (ℝ≥0 × ℝ) :=
    Ioc (0 : ℝ≥0) (Real.toNNReal T) ×ˢ Iio (0 : ℝ)
  have hSm : MeasurableSet S :=
    measurableSet_Ioc.prod measurableSet_Iio
  obtain ⟨K, hK, hReward⟩ :=
    avram_bvb_phys53_original_discounted_negative_mark_uniform_bound
      q hq w C hFinite hw_cont hw_neg
  refine ⟨K, hK, ?_⟩
  let Nenn : Ω → ℝ≥0∞ := fun ω => (NX ω) S
  have hm : Measurable Nenn := by
    simpa [Nenn, NX, S] using
      (avram_p2_e_compensator_original_intrinsic_marked_count_measurable
        X 0 (Real.toNNReal T) (show (0 : ℝ≥0) ≤ Real.toNNReal T from bot_le)
          (Iio (0 : ℝ)) measurableSet_Iio)
  have hrate :=
    avram_wave7_01_bv_finite_activity_all_start_actual_negative_predictable_rectangle
      X hBV hActivity 0 (Real.toNNReal T)
      (show (0 : ℝ≥0) ≤ Real.toNNReal T from bot_le)
      Set.univ MeasurableSet.univ
  have hlim :
      (∫⁻ ω, Nenn ω ∂P) =
        ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) * X.ν (Iio (0 : ℝ)) := by
    simpa [Nenn, NX, S, MeasureTheory.setLIntegral_univ] using hrate
  have hfin :
      (∫⁻ ω, Nenn ω ∂P) < ⊤ := by
    rw [hlim]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hActivity
  have hzero : P {ω : Ω | Nenn ω = ⊤} = 0 :=
    measure_eq_top_of_lintegral_ne_top hm.aemeasurable (ne_of_lt hfin)
  have hcount : ∀ᵐ ω ∂P, Nenn ω ≠ ⊤ := by
    rw [ae_iff]
    simpa only [not_ne_iff] using hzero
  intro n
  filter_upwards [hcount] with ω hω
  have hSfinite : (NX ω) S < ⊤ := lt_top_iff_ne_top.mpr hω
  let f : ℝ≥0 × ℝ → ℝ := fun p => H n ((p.1, ω), p.2)
  have hδ : 0 ≤ δ n := div_nonneg hT.le (by positivity)
  have hSupport : ∀ p : ℝ≥0 × ℝ, p ∉ S → f p = 0 := by
    intro p hp
    by_cases hmask :
        0 < p.1 ∧ (p.1 : ℝ) < T - δ n ∧
        (p.1 : ℝ≥0∞) ≤ ruinTime X x D ω ∧
        0 ≤ U p.1 ω ∧ ENNReal.ofReal (U p.1 ω) ≤ C ∧ p.2 < 0
    · exfalso
      apply hp
      rcases hmask with ⟨hp0, hpT, hpR, hpU, hpC, hpz⟩
      have hTbound : (p.1 : ℝ) ≤ T :=
        le_of_lt (lt_of_lt_of_le hpT (sub_le_self T hδ))
      have hpnn : p.1 ≤ Real.toNNReal T := by
        have hReal : (p.1 : ℝ) ≤ (Real.toNNReal T : ℝ) := by
          simpa only [Real.coe_toNNReal T hT.le] using hTbound
        exact_mod_cast hReal
      exact ⟨⟨hp0, hpnn⟩, hpz⟩
    · simp only [f, H, if_neg hmask]
  have hBound : ∀ p : ℝ≥0 × ℝ, p ∈ S → ‖f p‖ ≤ K := by
    intro p hp
    by_cases hmask :
        0 < p.1 ∧ (p.1 : ℝ) < T - δ n ∧
        (p.1 : ℝ≥0∞) ≤ ruinTime X x D ω ∧
        0 ≤ U p.1 ω ∧ ENNReal.ofReal (U p.1 ω) ≤ C ∧ p.2 < 0
    · rcases hmask with ⟨hp0, hpT, hpR, hpU, hpC, hpz⟩
      have hmask' :
          0 < p.1 ∧ (p.1 : ℝ) < T - δ n ∧
          (p.1 : ℝ≥0∞) ≤ ruinTime X x D ω ∧
          0 ≤ U p.1 ω ∧ ENNReal.ofReal (U p.1 ω) ≤ C ∧ p.2 < 0 :=
        ⟨hp0, hpT, hpR, hpU, hpC, hpz⟩
      have hpoint :=
        hReward (p.1 : ℝ) (U p.1 ω) p.2
          (NNReal.coe_nonneg _) hpU hpC hpz
      simpa only [f, H, if_pos hmask', Real.norm_eq_abs] using hpoint
    · simp only [f, H, if_neg hmask, norm_zero]
      exact hK
  by_cases hf : Integrable f (NX ω)
  · have hMain :=
      avram_bvb_phys54_supported_integral_norm_le_count
        (NX ω) S hSm hSfinite f hf hSupport K hK hBound
    simpa only [f, J, N, Nenn, S] using hMain
  · have hZero : (∫ p, f p ∂(NX ω)) = 0 := integral_undef hf
    change ‖∫ p, f p ∂(NX ω)‖ ≤ K * ((NX ω) S).toReal
    rw [hZero, norm_zero]
    exact mul_nonneg hK ENNReal.toReal_nonneg
