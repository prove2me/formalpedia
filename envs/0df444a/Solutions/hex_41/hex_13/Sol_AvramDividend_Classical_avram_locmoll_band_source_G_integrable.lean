-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_source_G_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:33:52.104276+00:00
-- url     : https://prove2.me/submissions/2f301093-9826-4f0a-8e08-499d5818019a

import Mathlib
import Theorems.hex_2e.hex_d6.Thm_AvramDividend_Classical_avram_gledger74_measurable_original_clipped_NNReal_clock_to_real
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_d8.hex_a9.Thm_AvramDividend_Classical_avram_wave7_17_original_finite_clock_predictable_left_reserve_jointly_measurable
import Theorems.hex_ff.hex_d7.Thm_AvramDividend_Classical_avram_locmoll_band_left_limit_cap
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    Integrable G P := by 
  intro G
  classical
  haveI : IsProbabilityMeasure P := X.isProbability
  let f : ℝ → ℝ := fun y => X.generator g y - q * g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc : ∀ y, clip y ∈ Icc δ R := fun y =>
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hfc : ContinuousOn f (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hfclip : Continuous (f ∘ clip) :=
    hfc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hfc.norm).bddAbove
  let U : Ω × ℝ → ℝ := fun p =>
    if p.2.toNNReal ≤ T.toNNReal then
      Function.leftLim (fun s : ℝ≥0 => x + X.X s p.1 - rightLimit D s p.1) p.2.toNNReal
    else 0
  have hU : Measurable U := (avram_wave7_17_original_finite_clock_predictable_left_reserve_jointly_measurable
    X x D hD.1.1 T.toNNReal).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hθm : Measurable (fun ω => (θ ω : ℝ)) := by
    convert avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hstop.measurable' T.toNNReal using 1
    funext ω
    rw [min_eq_right (hθle ω)]
  let A : Set (Ω × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ (θ p.1 : ℝ)}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hθm.comp measurable_fst))
  let F : Ω × ℝ → ℝ := A.indicator (fun p => Real.exp (-(q*p.2)) * f (clip (U p)))
  have hF : Measurable F :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg).mul
      (hfclip.measurable.comp hU)).indicator hA
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hInt : Integrable F (P.prod μ) := by
    apply Integrable.of_bound hF.aestronglyMeasurable (max K 0)
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : p ∈ A
    · rw [show F p = Real.exp (-(q*p.2)) * f (clip (U p)) from indicator_of_mem hp _,
        norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-(q*p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le hp.1.le))
      have hb := (hK ⟨clip (U p),hc _,rfl⟩).trans (le_max_left K 0)
      exact (mul_le_mul he hb (norm_nonneg _) (by norm_num)).trans (by simp)
    · rw [show F p = 0 from indicator_of_notMem hp _,norm_zero]
      exact le_max_right _ _
  apply hInt.integral_prod_left.congr
  apply Filter.Eventually.of_forall
  intro ω
  have hθT : (θ ω : ℝ) ≤ T := by
    simpa only [Real.coe_toNNReal _ hT] using (NNReal.coe_le_coe.mpr (hθle ω))
  have hsub : Ioc (0 : ℝ) (θ ω : ℝ) ⊆ Ioc 0 T :=
    fun t ht => ⟨ht.1,ht.2.trans hθT⟩
  change (∫ t, (Ioc (0 : ℝ) (θ ω : ℝ)).indicator
    (fun t => Real.exp (-(q*t)) * f (clip (U (ω,t)))) t ∂μ) = G ω
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1.le
  have htθ : t.toNNReal ≤ θ ω := NNReal.coe_le_coe.mp (by rw [htc]; exact ht.2)
  have ht0 : 0 < t.toNNReal := by exact_mod_cast (show (0 : ℝ) < (t.toNNReal : ℝ) by rw [htc]; exact ht.1)
  have hu := (avram_locmoll_band_left_limit_cap X x C D hD δ R θ hprefix ω t.toNNReal ht0 htθ).1
  simp only [U,if_pos (htθ.trans (hθle ω))]
  simp only [clip,min_eq_right hu.2,max_eq_right hu.1]
  rfl
