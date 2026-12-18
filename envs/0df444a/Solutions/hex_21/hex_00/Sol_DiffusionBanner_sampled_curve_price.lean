-- Prove2me | solution 1 for DiffusionBanner.sampled_curve_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:30:40.20623+00:00
-- url     : https://prove2.me/submissions/d41461ba-2888-4916-b5a1-b747252f5a7b

import Definitions.hex_ed.hex_80.Def_DiffusionBanner_SampledPrice
import Theorems.hex_90.hex_3f.Thm_DiffusionBanner_myerson_lemma

open DiffusionBanner Function MeasureTheory Set

theorem solution {n : ℕ} (x : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (b : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hXmeas : Measurable (uncurry X))
    (hX01 : ∀ ω z, 0 ≤ z → 0 ≤ X ω z ∧ X ω z ≤ 1)
    (hmean : ∀ z, 0 ≤ z → ∫ ω, X ω z ∂P = x (update b i z) i) :
    (∀ b' : ℝ, 0 ≤ b' → ∫ ω, sampledPrice X ω b' ∂P = myersonPayment x (update b i b') i) ∧
      (MonotoneOn (fun z => x (update b i z) i) (Set.Ici 0) →
        ∀ m : ℝ, 0 ≤ m → ∀ b' : ℝ, 0 ≤ b' →
          m * x (update b i b') i - ∫ ω, sampledPrice X ω b' ∂P ≤
            m * x (update b i m) i - ∫ ω, sampledPrice X ω m ∂P)  := by
  have price (r : ℝ) (hr : 0 ≤ r) :
      ∫ ω, sampledPrice X ω r ∂P = myersonPayment x (update b i r) i := by
    let Q := volume.restrict (Ioc 0 r)
    have hsec : Integrable (fun ω => X ω r) P := by
      apply (integrable_const (1 : ℝ)).mono'
      · exact (hXmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · filter_upwards with ω
        simpa [Real.norm_eq_abs, abs_of_nonneg (hX01 ω r hr).1] using (hX01 ω r hr).2
    have hprod : Integrable (uncurry X) (P.prod Q) := by
      apply (integrable_const (1 : ℝ)).mono' hXmeas.aestronglyMeasurable
      have hmem : ∀ᵐ t ∂Q, t ∈ Ioc 0 r := ae_restrict_mem measurableSet_Ioc
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae hmem] with p hp
      have h := hX01 p.1 p.2 hp.1.le
      simpa [uncurry, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    simp only [sampledPrice, myersonPayment, update_self, update_idem, intervalIntegral.integral_of_le hr]
    have inner : Integrable (fun ω => ∫ z, X ω z ∂Q) P := hprod.integral_prod_left
    change (∫ ω, r * X ω r - (∫ z, X ω z ∂Q) ∂P) = r * x (update b i r) i - ∫ z, x (update b i z) i ∂Q
    rw [integral_sub (hsec.const_mul r) inner, integral_const_mul,
      hmean r hr, integral_integral_swap hprod]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => hmean t ht.1.le
  refine ⟨price, ?_⟩
  intro mono m hm r hr
  rw [price r hr, price m hm]
  exact (myerson_lemma x i b mono).1 m hm r hr
