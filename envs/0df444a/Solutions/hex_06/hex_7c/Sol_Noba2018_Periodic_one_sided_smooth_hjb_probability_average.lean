-- Prove2me | solution 1 for Noba2018.Periodic.one_sided_smooth_hjb_probability_average
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:52:22.404412+00:00
-- url     : https://prove2.me/submissions/a85b2226-c83e-40ac-a931-520c20c5dc24

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
import Theorems.hex_99.hex_7e.Thm_Noba2018_Periodic_smooth_one_sided_probability_average
import Theorems.hex_57.hex_61.Thm_Noba2018_Periodic_discounted_generator_commutes_with_positive_compact_average
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- A candidate that is continuous on the nonnegative half-line and is zero
on the negative half-line is locally integrable, even if it jumps at zero. -/
private theorem periodic_candidate_locally_integrable (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ∀ x < 0, f x = 0) : LocallyIntegrable f volume := by
  let G := fun x => f (max 0 x)
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_const.max continuous_id).continuousOn
      (fun x _ => mem_Ici.2 (le_max_left _ _))
  have he : (Ici 0).indicator G = f := by
    funext x
    by_cases h : 0 ≤ x
    · simp [G,h]
    · simp [h,hz x (lt_of_not_ge h)]
  rw [← he]
  exact hG.locallyIntegrable.indicator measurableSet_Ici

private theorem measurable_continuous_on_nonnegative_zero_negative (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hzero : ∀ x < 0, f x = 0) : Measurable f := by
  let G := fun _ : ℝ => (0 : ℝ)
  have he : (Ici 0).piecewise f G = f := by
    funext x
    by_cases h : 0 ≤ x
    · simp [h]
    · simp [G,h,hzero x (lt_of_not_ge h)]
  rw [← he]
  exact hf.measurable_piecewise continuousOn_const measurableSet_Ici

/-- Translated bounded-continuous-halfline, zero-negative test values are
integrable against every compactly supported finite shift law. -/
private theorem integrable_shifted_of_zero_negative
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hf : Measurable f) (hZero : ∀ y < 0, f y = 0)
    (hCont : ContinuousOn f (Ici 0)) :
    Integrable (fun s => f (x+s)) μ := by
  let R := max 0 (x+b)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable) B
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hB _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hZero _ (lt_of_not_ge h),hB0]

/-- Predictable feasible clipping is necessary because admissibility only
bounds the actual payments at arrival epochs, not the policy version away from them. -/
private theorem clipped_intervention_gain_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (z v : ℝ) (hz : 0 ≤ z) :
    let l := min (max 0 v) (max 0 z)
    0 ≤ intervention f z ∧ l + f (z-l) - f z ≤ intervention f z := by
  dsimp only
  let g := fun l : ℝ => l + f (z-l) - f z
  have hg : ContinuousOn g (Icc 0 z) := by
    refine (continuousOn_id.add (hf.comp (continuous_const.sub continuous_id).continuousOn ?_)).sub continuousOn_const
    intro l hl
    exact sub_nonneg.mpr hl.2
  have hb : BddAbove {y : ℝ | ∃ l ∈ Icc (0 : ℝ) z, y = l + f (z-l) - f z} := by
    have hc := (isCompact_Icc : IsCompact (Icc (0 : ℝ) z)).image_of_continuousOn hg
    have hi : g '' Icc 0 z = {y : ℝ | ∃ l ∈ Icc (0 : ℝ) z, y = l + f (z-l) - f z} := by
      ext y
      simp only [mem_image,mem_ofPred_eq]
      exact exists_congr fun l => and_congr_right fun _ => eq_comm
    exact hi ▸ hc.bddAbove
  constructor
  · exact le_csSup hb ⟨0,⟨le_rfl,hz⟩,by ring_nf⟩
  · exact le_csSup hb
      ⟨min (max 0 v) (max 0 z),⟨le_min (le_max_left _ _) (le_max_left _ _),
        (min_le_right _ _).trans_eq (max_eq_right hz)⟩,rfl⟩

/-- After commuting the generator with averaging, feasible-action inequalities
are averaged before taking their supremum. In particular no measurability
hypothesis on the nonlinear intervention supremum is needed. -/
private theorem one_sided_average_hjb_of_generator_commutation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0))
    (hHJB : ∀ x > 0, discountedGenerator L q f x+r*intervention f x ≤ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 < s)
    (hIntf : ∀ x ≥ 0, Integrable (fun s => f (x+s)) μ)
    (hIntΓ : ∀ x ≥ 0, Integrable (fun s => discountedGenerator L q f (x+s)) μ)
    (g : ℝ → ℝ) (hg : ∀ y, g y = ∫ s, f (y+s) ∂μ)
    (hΓ : ∀ x ≥ 0, discountedGenerator L q g x =
      ∫ s, discountedGenerator L q f (x+s) ∂μ) :
    ∀ x ≥ 0, discountedGenerator L q g x+r*intervention g x ≤ 0 := by
  intro x hx
  have haction (l : ℝ) (hl : l ∈ Icc (0 : ℝ) x) :
      discountedGenerator L q g x+r*(l+g (x-l)-g x) ≤ 0 := by
    have hAlmost : ∀ᵐ s ∂μ, discountedGenerator L q f (x+s) +
        r*(l+f (x-l+s)-f (x+s)) ≤ 0 := by
      filter_upwards [hμ] with s hs
      have hxs : 0 < x+s := by linarith
      have hclip := (clipped_intervention_gain_bound f hf (x+s) l hxs.le).2
      have hl' : l ≤ max 0 (x+s) := hl.2.trans ((le_add_of_nonneg_right hs.le).trans (le_max_right _ _))
      have hc : l+f (x-l+s)-f (x+s) ≤ intervention f (x+s) := by
        simpa only [max_eq_right hl.1, min_eq_left hl', add_sub_right_comm] using hclip
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hc hr.le) _).trans (hHJB _ hxs)
    have h₁ := hIntΓ x hx
    have h₂ := hIntf (x-l) (sub_nonneg.mpr hl.2)
    have h₃ := hIntf x hx
    have h₄ : Integrable (fun _ : ℝ => l) μ := integrable_const l
    have h₅ : Integrable (fun s => l+f (x-l+s)-f (x+s)) μ := (h₄.add h₂).sub h₃
    have h := integral_mono_ae (h₁.add (h₅.const_mul r)) (integrable_const 0) hAlmost
    change (∫ s, discountedGenerator L q f (x+s) +
      r*(l+f (x-l+s)-f (x+s)) ∂μ) ≤ ∫ s : ℝ, (0 : ℝ) ∂μ at h
    have hsplit : (∫ s, l+f (x-l+s)-f (x+s) ∂μ) =
        (∫ s, l+f (x-l+s) ∂μ) - ∫ s, f (x+s) ∂μ := by
      simpa only [Pi.add_apply] using integral_sub (h₄.add h₂) h₃
    rw [integral_add h₁ (h₅.const_mul r), integral_const_mul, hsplit,
      integral_add h₄ h₂, integral_const, probReal_univ, one_smul,
      ← hg (x-l), ← hg x, ← hΓ x hx, integral_zero] at h
    exact h
  have hle : intervention g x ≤ -discountedGenerator L q g x/r := by
    apply csSup_le
    · exact ⟨_,0,⟨le_rfl,hx⟩,rfl⟩
    · rintro y ⟨l,hl,rfl⟩
      apply (le_div_iff₀ hr).2
      have h := haction l hl
      linarith
  have hfinal := mul_le_mul_of_nonneg_left hle hr.le
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hr)] at hfinal
  linarith

/-- Smooth positive-shift approximants retain the HJB exactly at every
nonnegative reserve, including zero; they are eventually zero sufficiently
far to the left and approximate the original from its right-continuous side. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (f : ℝ → ℝ)
    (hzero : ∀ x < 0, f x = 0) (hnonneg : ∀ x, 0 ≤ f x)
    (hCont : ContinuousOn f (Ici 0)) (hSmooth : KLP2012.SufficientlySmooth L f)
    (hHJB : ∀ x > 0, discountedGenerator L q f x+r*intervention f x ≤ 0) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ s ∂μ, s ∈ Icc ε (2*ε)) ∧ (∀ x, g x = ∫ s, f (x+s) ∂μ) ∧
      ContDiff ℝ 2 g ∧ (∀ y ≤ -(3*ε), g y = 0) ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x ≥ 0, L.GeneratorIntegrable g x ∧ discountedGenerator L q g x+r*intervention g x ≤ 0 := by
  obtain ⟨μ,hprob,hμ,hsmooth⟩ := smooth_one_sided_probability_average ε hε f
    (periodic_candidate_locally_integrable f hCont hzero)
  letI : IsProbabilityMeasure μ := hprob
  let g := fun x => ∫ s, f (x+s) ∂μ
  have hf := measurable_continuous_on_nonnegative_zero_negative f hCont hzero
  have hpos : ∀ᵐ s ∂μ, 0 < s := hμ.mono fun s hs => hε.trans_le hs.1
  have hfint := fun y => integrable_shifted_of_zero_negative μ ε (2*ε) y hμ f hf hzero hCont
  have hΓ (x : ℝ) (hx : 0 ≤ x) := discounted_generator_commutes_with_positive_compact_average
    L μ ε (2*ε) x q (by linarith) hμ (by linarith) f hf hzero hCont hSmooth g (fun _ => rfl)
  have hH := one_sided_average_hjb_of_generator_commutation L q r hr f hCont hHJB μ hpos
    (fun y _ => hfint y) (fun y hy => (hΓ y hy).2.1) g (fun _ => rfl)
    (fun y hy => (hΓ y hy).2.2)
  refine ⟨μ,g,hprob,hμ,(fun _ => rfl),hsmooth,?_,?_,fun x hx => ⟨(hΓ x hx).1,hH x hx⟩⟩
  · intro y hy
    change (∫ s, f (y+s) ∂μ) = 0
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hμ] with s hs
    exact hzero _ (by linarith [hs.2])
  · exact fun x => integral_nonneg fun s => hnonneg (x+s)
