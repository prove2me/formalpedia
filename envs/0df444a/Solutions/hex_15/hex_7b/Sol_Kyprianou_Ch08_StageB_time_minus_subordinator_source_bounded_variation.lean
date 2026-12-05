-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.time_minus_subordinator_source_bounded_variation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:12:01.836467+00:00
-- url     : https://prove2.me/submissions/2c966e1a-5616-4dd1-8c74-bcdbb28a88e7

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_79.hex_f9.Thm_Kyprianou_Ch08_StageB_time_minus_levy_clock_is_levy
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch01 Kyprianou.Ch06 Kyprianou.Ch08

/-- The actual unit-time minus finite-variation subordinator path
forms a spectrally negative source model with bounded variation. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsLevyProcess S P) (hM : ∀ t, Measurable (S t))
    (b : ℝ) (ν : Measure ℝ) (hT : IsLevyKhintchineTriplet P S b 0 ν)
    (hνpos : ν (Iio (0 : ℝ)) = 0)
    (hsmall : IntegrableOn (fun x : ℝ => min 1 |x|) (Ioi 0) ν)
    (hNot : ¬ (∀ᵐ w ∂P, Antitone (fun (t : ℝ≥0) => (t : ℝ) - S t w))) :
    ∃ D : SpectrallyNegativeModel Ω P,
      D.X = (fun (t : ℝ≥0) w => (t : ℝ) - S t w) ∧
      HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure := by
  let X : ℝ≥0 → Ω → ℝ := fun t w => (t : ℝ) - S t w
  let Y : ℝ≥0 → Ω → ℝ := fun t w => -S t w
  let μ : Measure ℝ := ν.map (fun x : ℝ => -x)
  have hYn : IsLevyKhintchineTriplet P Y (-b) 0 μ :=
    (realLevyTripletReflectedV1 P S b 0 ν hT).1
  have hμ : IsLevyMeasure μ := ⟨hYn.1, hYn.2.1⟩
  have hmY (t : ℝ≥0) : Measurable (Y t) := (hM t).neg
  have hmX (t : ℝ≥0) : Measurable (X t) := measurable_const.sub (hM t)
  have hch (Z : ℝ≥0 → Ω → ℝ) (hZ : ∀ t, Measurable (Z t)) (t : ℝ≥0) (ξ : ℝ) :
      (∫ w, Complex.exp (Complex.I * (↑(ξ * Z t w) : ℂ)) ∂P) =
        charFun (P.map (Z t)) ξ := by
    rw [charFun_apply_real, integral_map (hZ t).aemeasurable (by fun_prop)]
    apply integral_congr_ae
    exact ae_of_all P fun w => congrArg Complex.exp (by push_cast; ring)
  have hK (ξ : ℝ) : levyCompensatedIntegrand ξ =
      (fun x : ℝ => Complex.exp (Complex.I * (↑(ξ * x) : ℂ)) - 1 -
        (if |x| < 1 then Complex.I * (↑(ξ * x) : ℂ) else 0)) := by
    funext z
    have he : (z : ℂ) * (ξ : ℂ) * Complex.I =
        Complex.I * (↑(ξ * z) : ℂ) := by push_cast; ring
    by_cases hz : |z| < 1 <;> simp [levyCompensatedIntegrand, hz, he]
  have hChar (t : ℝ≥0) (ξ : ℝ) :
      charFun (P.map (X t)) ξ =
        Complex.exp ((↑(t : ℝ) : ℂ) * levyTripleExponent ⟨1 - b, 0, μ, hμ⟩ ξ) := by
    rw [← hch X hmX t ξ]
    have he (w : Ω) : Complex.exp (Complex.I * (↑(ξ * X t w) : ℂ)) =
        Complex.exp (Complex.I * (↑(ξ * (t : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * (↑(ξ * Y t w) : ℂ)) := by
      rw [← Complex.exp_add]
      dsimp [X, Y]
      congr 1
      push_cast
      ring
    simp_rw [he, integral_const_mul]
    rw [hYn.2.2.2 t ξ, ← Complex.exp_add, levyTripleExponent, hK]
    congr 1
    push_cast
    ring
  have hneg : μ (Ici (0 : ℝ)) = 0 := by
    rw [show μ = ν.map (fun x : ℝ => -x) from rfl, Measure.map_apply measurable_neg measurableSet_Ici]
    have hpre : (fun x : ℝ => -x) ⁻¹' Ici 0 = Iio 0 ∪ {0} := by
      ext z
      simp only [mem_preimage, mem_Ici, mem_union, mem_Iio, mem_singleton_iff]
      rw [neg_nonneg, le_iff_lt_or_eq]
    rw [hpre]
    exact measure_union_null hνpos hT.1
  let D : SpectrallyNegativeModel Ω P :=
    ⟨X, Kyprianou.Ch08.StageB.time_minus_levy_clock_is_levy P S hS,
      ⟨1 - b, 0, μ, hμ⟩, hChar, hneg, 0, le_rfl, by norm_num, hNot⟩
  refine ⟨D, rfl, rfl, ?_⟩
  change (∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂μ) < ⊤
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo, neg_lt_neg_iff, neg_lt_zero]
    constructor <;> rintro ⟨a, b⟩
    · exact ⟨b, a⟩
    · exact ⟨b, a⟩
  rw [show μ = ν.map (fun x : ℝ => -x) from rfl, Measure.restrict_map measurable_neg measurableSet_Ioo,
    hpre, lintegral_map (by fun_prop) measurable_neg]
  simp only [Function.comp_apply, abs_neg]
  have hI : IntegrableOn (fun z : ℝ => min 1 |z|) (Ioo 0 1) ν :=
    hsmall.mono_set Ioo_subset_Ioi_self
  have hnn : 0 ≤ᵐ[ν.restrict (Ioo (0 : ℝ) 1)] (fun z : ℝ => min 1 |z|) :=
    Filter.Eventually.of_forall fun z => le_min zero_le_one (abs_nonneg z)
  have hfin := (hasFiniteIntegral_iff_ofReal hnn).mp hI.hasFiniteIntegral
  refine Eq.mpr (congrArg (fun x : ℝ≥0∞ => x < ⊤) ?_) hfin
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (μ := ν) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with z hz
  change 0 < z ∧ z < 1 at hz
  rw [min_eq_right (by simpa [abs_of_nonneg hz.1.le] using hz.2.le)]
