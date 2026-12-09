-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.normalizedLaplaceDeterminesRightLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:43.764733+00:00
-- url     : https://prove2.me/submissions/b9003106-2380-474c-9f17-aa5a5111cc1e

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {ι : Type*} (l : Filter ι) [l.NeBot] (tSeq : ι → ℝ)
    (htSeq : Tendsto tSeq l atTop) (f : ℝ → ℝ) (s k : ℝ) (r : EReal) (hs : 0 < s)
    (hf : Measurable f) (hn : ∀ x > 0, 0 ≤ f x)
    (hI : IntegrableOn (fun x : ℝ => Real.exp (-s*x)*f x) (Ioi 0))
    (hR : Tendsto (fun x => (f x : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 r))
    (hK : Tendsto (fun i => tSeq i*(∫ x in Ioi (0 : ℝ), Real.exp (-tSeq i*x)*f x))
      l (𝓝 k)) :
    r = (k : EReal) := by
  let G (t x : ℝ) := Real.exp (-t*x)*f x
  let A (t : ℝ) := t*(∫ x in Ioi (0 : ℝ), G t x)
  have hIt (t : ℝ) (ht : s ≤ t) : IntegrableOn (G t) (Ioi 0) := by
    refine hI.mono' (((show Measurable (fun x : ℝ => Real.exp (-t*x)) from by fun_prop).mul hf).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    have hfx := hn x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hfx)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hx.le)) hfx
  have hPos (t x : ℝ) (hx : 0 < x) : 0 ≤ G t x := mul_nonneg (Real.exp_pos _).le (hn x hx)
  have hSplit (t δ : ℝ) (ht : s ≤ t) (hδ : 0 < δ) :
      (∫ x in Ioc (0 : ℝ) δ, G t x) + (∫ x in Ioi δ, G t x) =
        ∫ x in Ioi (0 : ℝ), G t x := by
    have H := intervalIntegral.integral_interval_add_Ioi (hIt t ht)
      ((hIt t ht).mono_set (Ioi_subset_Ioi hδ.le))
    simpa [intervalIntegral.integral_of_le hδ.le] using H
  have hTail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun t : ℝ => t*(∫ x in Ioi δ, G t x)) atTop (𝓝 0) := by
    let C := ∫ x in Ioi δ, G s x
    have hm : Tendsto (fun t : ℝ => t*Real.exp (-δ*t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ
    have H : Tendsto (fun t : ℝ => t*Real.exp (-(t-s)*δ)*C) atTop (𝓝 0) := by
      have hh := hm.mul_const (Real.exp (s*δ)*C)
      rw [zero_mul] at hh
      refine hh.congr fun t => ?_
      rw [show -(t-s)*δ = -δ*t+s*δ by ring, Real.exp_add]
      ring
    refine squeeze_zero' ?_ ?_ H
    · filter_upwards [eventually_ge_atTop s] with t ht
      exact mul_nonneg (hs.le.trans ht) (setIntegral_nonneg measurableSet_Ioi (fun x hx => hPos t x (hδ.trans hx)))
    · filter_upwards [eventually_ge_atTop s] with t ht
      have hI0 := (hI.mono_set (Ioi_subset_Ioi hδ.le)).const_mul (Real.exp (-(t-s)*δ))
      have hle := setIntegral_mono_on ((hIt t ht).mono_set (Ioi_subset_Ioi hδ.le)) hI0
        measurableSet_Ioi (fun x (hx : δ < x) => by
          change Real.exp (-t*x)*f x ≤ Real.exp (-(t-s)*δ)*(Real.exp (-s*x)*f x)
          rw [← mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx.le)])) (hn x (hδ.trans hx)))
      rw [MeasureTheory.integral_const_mul] at hle
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hle (hs.le.trans ht)
  have hExpLimit (δ : ℝ) (hδ : 0 < δ) (a : ℝ) :
      Tendsto (fun t : ℝ => t*(∫ x in Ioc (0 : ℝ) δ, a*Real.exp (-t*x))) atTop (𝓝 a) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-t*δ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by
        have h := tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
        exact h.congr (fun t => by simp only [id_eq]; ring))
    have hh := (he.const_sub (1 : ℝ)).const_mul a
    simp only [sub_zero,mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hInt := exp_neg_integrableOn_Ioi 0 ht
    have hEval (x : ℝ) : ∫ y in Ioi x, Real.exp (-t*y) = Real.exp (-t*x)/t := by
      simpa only [neg_div,div_neg,neg_neg] using integral_exp_mul_Ioi (neg_neg_of_pos ht) x
    have hSub : (∫ y in Ioc (0 : ℝ) δ, Real.exp (-t*y)) =
        (∫ y in Ioi (0 : ℝ), Real.exp (-t*y))-(∫ y in Ioi δ, Real.exp (-t*y)) := by
      have H := intervalIntegral.integral_interval_add_Ioi hInt (hInt.mono_set (Ioi_subset_Ioi hδ.le))
      rw [intervalIntegral.integral_of_le hδ.le] at H
      linarith
    rw [MeasureTheory.integral_const_mul, hSub, hEval 0, hEval δ]
    simp only [mul_zero,Real.exp_zero]
    field_simp [ht.ne'] <;> ring
  rcases lt_trichotomy r (k : EReal) with hl | he | hu
  · obtain ⟨a, hra, hak⟩ := EReal.exists_between_coe_real hl
    have hL : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < a :=
      (hR.eventually (Iio_mem_nhds hra)).mono fun x hx => EReal.coe_lt_coe_iff.mp hx
    obtain ⟨b, hb, hB⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hL
    let δ := b/2
    have hδ : 0 < δ := half_pos hb
    have hComp : ∀ᶠ t : ℝ in atTop, A t ≤
        t*(∫ x in Ioc (0 : ℝ) δ, a*Real.exp (-t*x)) + t*(∫ x in Ioi δ, G t x) := by
      filter_upwards [eventually_ge_atTop s] with t ht
      have ht0 : 0 < t := hs.trans_le ht
      have hdom : IntegrableOn (fun x : ℝ => a*Real.exp (-t*x)) (Ioc 0 δ) :=
        ((exp_neg_integrableOn_Ioi 0 ht0).mono_set Ioc_subset_Ioi_self).const_mul a
      have hv := setIntegral_mono_on ((hIt t ht).mono_set Ioc_subset_Ioi_self) hdom
        measurableSet_Ioc (fun x (hx : x ∈ Ioc (0 : ℝ) δ) => by
          change Real.exp (-t*x)*f x ≤ a*Real.exp (-t*x)
          rw [mul_comm a]
          exact mul_le_mul_of_nonneg_left (hB ⟨hx.1,hx.2.trans_lt (half_lt_self hb)⟩).le (Real.exp_pos _).le)
      rw [show A t = t*((∫ x in Ioc (0 : ℝ) δ,G t x)+(∫ x in Ioi δ,G t x)) by rw [hSplit t δ ht hδ], mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hv ht0.le) le_rfl
    have hLim := (hExpLimit δ hδ a).add (hTail δ hδ)
    have hka : k ≤ a := le_of_tendsto_of_tendsto hK
      (by simpa only [add_zero,Function.comp_def] using hLim.comp htSeq) (htSeq.eventually hComp)
    exact (hka.not_gt (EReal.coe_lt_coe_iff.mp hak)).elim
  · exact he
  · obtain ⟨a,hka,har⟩ := EReal.exists_between_coe_real hu
    have hL : ∀ᶠ x in 𝓝[>] (0 : ℝ), a < f x :=
      (hR.eventually (Ioi_mem_nhds har)).mono fun x hx => EReal.coe_lt_coe_iff.mp hx
    obtain ⟨b,hb,hB⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hL
    let δ := b/2
    have hδ : 0 < δ := half_pos hb
    have hComp : ∀ᶠ t : ℝ in atTop, t*(∫ x in Ioc (0 : ℝ) δ, a*Real.exp (-t*x)) ≤ A t := by
      filter_upwards [eventually_ge_atTop s] with t ht
      have ht0 : 0 < t := hs.trans_le ht
      have hdom : IntegrableOn (fun x : ℝ => a*Real.exp (-t*x)) (Ioc 0 δ) :=
        ((exp_neg_integrableOn_Ioi 0 ht0).mono_set Ioc_subset_Ioi_self).const_mul a
      have hv := setIntegral_mono_on hdom ((hIt t ht).mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc (fun x (hx : x ∈ Ioc (0 : ℝ) δ) => by
          change a*Real.exp (-t*x) ≤ Real.exp (-t*x)*f x
          rw [mul_comm a]
          exact mul_le_mul_of_nonneg_left (hB ⟨hx.1,hx.2.trans_lt (half_lt_self hb)⟩).le (Real.exp_pos _).le)
      have hp := setIntegral_nonneg (μ := volume) measurableSet_Ioi (fun x hx => hPos t x (hδ.trans hx))
      rw [show A t = t*((∫ x in Ioc (0 : ℝ) δ,G t x)+(∫ x in Ioi δ,G t x)) by rw [hSplit t δ ht hδ] ]
      exact mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right hp)) ht0.le
    have hka' : a ≤ k := le_of_tendsto_of_tendsto ((hExpLimit δ hδ a).comp htSeq) hK
      (htSeq.eventually hComp)
    exact (hka'.not_gt (EReal.coe_lt_coe_iff.mp hka)).elim
