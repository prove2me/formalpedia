-- Prove2me | solution 1 for ExplainInfoDesign.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:30.078515+00:00
-- url     : https://prove2.me/submissions/157444d4-9135-40b5-8485-19cd7dca437f

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace T23L32

open ExplainInfoDesign
/-- bathtub bound (left). -/
theorem bath_left (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1)
    (b b' : ℝ) (hbb : b ≤ b') :
    (∫ θ in Icc b b', g θ) ^ 2 / 2 ≤ ∫ θ in Icc b b', g θ * (θ - b) := by
  set P := ∫ θ in Icc b b', g θ with hP
  have hgi : IntegrableOn g (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hg.aestronglyMeasurable ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
  have hP0 : 0 ≤ P := setIntegral_nonneg measurableSet_Icc fun θ _ => h0 θ
  have hPl : P ≤ b' - b := by
    have : P ≤ ∫ θ in Icc b b', (1:ℝ) := setIntegral_mono hgi (by simp) h1
    simpa [Real.volume_Icc, hbb] using this
  have hcont : ContinuousOn (fun θ : ℝ => θ - b - P) (Icc b b') := by fun_prop
  have hi2 : IntegrableOn (fun θ : ℝ => θ - b - P) (Icc b b') :=
    hcont.integrableOn_compact isCompact_Icc
  have hgi3 : IntegrableOn (fun θ => g θ * (θ - b - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact (show Measurable (fun θ => g θ * (θ - b - P)) by fun_prop).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  set ind : ℝ → ℝ := Set.indicator (Iio (b + P)) 1 with hind
  have hindi : IntegrableOn (fun θ => ind θ * (θ - b - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact ((measurable_const.indicator measurableSet_Iio).mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · simp only [hind, Set.indicator]; split_ifs <;> simp
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  have hpt : ∫ θ in Icc b b', ind θ * (θ - b - P) ≤ ∫ θ in Icc b b', g θ * (θ - b - P) := by
    apply setIntegral_mono_on hindi hgi3 measurableSet_Icc
    intro θ _
    simp only [hind, Set.indicator, mem_Iio, Pi.one_apply]
    split_ifs with h
    · nlinarith [h1 θ]
    · nlinarith [h0 θ]
  have hL : ∫ θ in Icc b b', ind θ * (θ - b - P) = - P ^ 2 / 2 := by
    have : (fun θ => ind θ * (θ - b - P)) = Set.indicator (Iio (b + P)) (fun θ => θ - b - P) := by
      funext θ; simp only [hind, Set.indicator]; split_ifs <;> simp
    rw [this, setIntegral_indicator measurableSet_Iio]
    have hs : Icc b b' ∩ Iio (b + P) = Ico b (b + P) := by
      ext θ; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
    rw [hs, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [integral_id]
    ring
  have hsplit : ∫ θ in Icc b b', g θ * (θ - b - P) =
      (∫ θ in Icc b b', g θ * (θ - b)) - P * P := by
    have : (fun θ => g θ * (θ - b - P)) = fun θ => g θ * (θ - b) - P * g θ := by
      funext θ; ring
    have hA : IntegrableOn (fun θ => g θ * (θ - b)) (Icc b b') := by
      refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b|)) ?_ ?_ ?_
      · simp
      · exact (show Measurable (fun θ => g θ * (θ - b)) by fun_prop).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun θ hθ => ?_
        rw [norm_mul]
        apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
        · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
        · rw [Real.norm_eq_abs]
          have := hθ.1; have := hθ.2
          rw [abs_le]; constructor <;>
            [nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b'];
             nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b']]
    rw [this, integral_sub hA (hgi.const_mul P), integral_const_mul, ← hP]
  rw [hsplit, hL] at hpt
  nlinarith

/-- bathtub bound (right). -/
theorem bath_right (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1)
    (b b' : ℝ) (hbb : b ≤ b') :
    (∫ θ in Icc b b', g θ) ^ 2 / 2 ≤ ∫ θ in Icc b b', g θ * (b' - θ) := by
  set P := ∫ θ in Icc b b', g θ with hP
  have hgi : IntegrableOn g (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hg.aestronglyMeasurable ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
  have hP0 : 0 ≤ P := setIntegral_nonneg measurableSet_Icc fun θ _ => h0 θ
  have hPl : P ≤ b' - b := by
    have : P ≤ ∫ θ in Icc b b', (1:ℝ) := setIntegral_mono hgi (by simp) h1
    simpa [Real.volume_Icc, hbb] using this
  have hcont : ContinuousOn (fun θ : ℝ => b' - θ - P) (Icc b b') := by fun_prop
  have hi2 : IntegrableOn (fun θ : ℝ => b' - θ - P) (Icc b b') :=
    hcont.integrableOn_compact isCompact_Icc
  have hgi3 : IntegrableOn (fun θ => g θ * (b' - θ - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact (show Measurable (fun θ => g θ * (b' - θ - P)) by fun_prop).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  set ind : ℝ → ℝ := Set.indicator (Ioi (b' - P)) 1 with hind
  have hindi : IntegrableOn (fun θ => ind θ * (b' - θ - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact ((measurable_const.indicator measurableSet_Ioi).mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · simp only [hind, Set.indicator]; split_ifs <;> simp
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  have hpt : ∫ θ in Icc b b', ind θ * (b' - θ - P) ≤ ∫ θ in Icc b b', g θ * (b' - θ - P) := by
    apply setIntegral_mono_on hindi hgi3 measurableSet_Icc
    intro θ _
    simp only [hind, Set.indicator, mem_Ioi, Pi.one_apply]
    split_ifs with h
    · nlinarith [h1 θ]
    · nlinarith [h0 θ]
  have hL : ∫ θ in Icc b b', ind θ * (b' - θ - P) = - P ^ 2 / 2 := by
    have : (fun θ => ind θ * (b' - θ - P)) = Set.indicator (Ioi (b' - P)) (fun θ => b' - θ - P) := by
      funext θ; simp only [hind, Set.indicator]; split_ifs <;> simp
    rw [this, setIntegral_indicator measurableSet_Ioi]
    have hs : Icc b b' ∩ Ioi (b' - P) = Ioc (b' - P) b' := by
      ext θ; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨by linarith, h3⟩, h1⟩
    rw [hs, ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [integral_id]
    ring
  have hsplit : ∫ θ in Icc b b', g θ * (b' - θ - P) =
      (∫ θ in Icc b b', g θ * (b' - θ)) - P * P := by
    have : (fun θ => g θ * (b' - θ - P)) = fun θ => g θ * (b' - θ) - P * g θ := by
      funext θ; ring
    have hA : IntegrableOn (fun θ => g θ * (b' - θ)) (Icc b b') := by
      refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b|)) ?_ ?_ ?_
      · simp
      · exact (show Measurable (fun θ => g θ * (b' - θ)) by fun_prop).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun θ hθ => ?_
        rw [norm_mul]
        apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
        · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
        · rw [Real.norm_eq_abs]
          have := hθ.1; have := hθ.2
          rw [abs_le]; constructor <;>
            [nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b'];
             nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b']]
    rw [this, integral_sub hA (hgi.const_mul P), integral_const_mul, ← hP]
  rw [hsplit, hL] at hpt
  nlinarith


/-- core arithmetic, case u2 ≤ u1. -/
theorem coreB (a c p1 p2 u1 u2 : ℝ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hs : p1 + p2 = 1)
    (hm : p1 * a + p2 * c = 1 / 2) (hac : a ≤ c) (h1 : p1 ≤ 2 * a) (h2 : p2 ≤ 2 * (1 - c))
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (h12 : u2 ≤ u1) :
    2 / 3 * (p1 * u1 + p2 * u2) ≤
      max (2 * a * u1 + max (2 * c - 4 * a) 0 * u2) (2 * (1 - c) * u2) := by
  have hp2' : p2 = 1 - p1 := by linarith
  subst hp2'
  have hA0 : 2 * a * u1 ≤ 2 * a * u1 + max (2 * c - 4 * a) 0 * u2 := by
    nlinarith [le_max_right (2 * c - 4 * a) 0]
  have hB0 : 2 * (1 - c) * u2 ≤ 2 * (1 - c) * u2 + max (4 * c - 2 * a - 2) 0 * u1 := by
    nlinarith [le_max_right (4 * c - 2 * a - 2) 0]
  rcases le_or_gt (c - a) (1 / 3) with hd | hd
  · by_cases hA : 2 / 3 * (p1 * u1 + (1 - p1) * u2) ≤ 2 * a * u1
    · exact le_trans hA (le_trans hA0 (le_max_left _ _))
    · push Not at hA
      refine le_trans ?_ (le_max_right _ _)
      have ea : 2 * a = 1 - 2 * (1 - p1) * (c - a) := by linarith
      have ec : 2 * (1 - c) = 1 - 2 * p1 * (c - a) := by linarith
      have q1 : (1 - p1) * (c - a) ≤ (1 - p1) * (1 / 3) := mul_le_mul_of_nonneg_left hd hp2.le
      have q2 : p1 * (c - a) ≤ p1 * (1 / 3) := mul_le_mul_of_nonneg_left hd hp1.le
      have ha : 1 + 2 * p1 ≤ 3 * (2 * a) := by linarith
      have hc : 3 - 2 * p1 ≤ 3 * (2 * (1 - c)) := by linarith
      have ha' := mul_le_mul_of_nonneg_right ha hu1
      have hc' := mul_le_mul_of_nonneg_right hc hu2
      have hu : u1 < 2 * (1 - p1) * u2 := by nlinarith
      have h4 : 4 * p1 * (1 - p1) ≤ 1 := by nlinarith [sq_nonneg (2 * p1 - 1)]
      have : 2 * p1 * u1 ≤ u2 := by nlinarith
      nlinarith
  · have hX : 2 * c - 4 * a ≤ max (2 * c - 4 * a) 0 := le_max_left _ _
    refine le_trans ?_ (le_max_left _ _)
    have e1 : 0 ≤ (u1 - u2) * (2 * a - 2 / 3 * p1) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ u2 * (2 * c - 2 * a - 2 / 3) := mul_nonneg hu2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hX hu2]

theorem sig_le_one {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (θ : ℝ) : π.sig s θ ≤ 1 := by
  rw [← π.sum_sig θ]; exact Finset.single_le_sum (fun i _ => π.sig_nonneg i θ) (Finset.mem_univ s)


theorem main (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (π : Scheme ℝ 2)
    (hp₁ : 0 < sigProb unifUnit π 0) (hp₂ : 0 < sigProb unifUnit π 1)
    (hμ₁ : postMean unifUnit π 0 ≤ 1 / 2) (hμ₂ : 1 / 2 ≤ postMean unifUnit π 1)
    (hu₁₂ : u (postMean unifUnit π 1) ≤ u (postMean unifUnit π 0)) :
    (2 / 3 : ℝ) * expUtil unifUnit u π ≤
      max (if 2 * postMean unifUnit π 0 < postMean unifUnit π 1 then
            unifPartUtil u [0, 2 * postMean unifUnit π 0,
              2 * postMean unifUnit π 1 - 2 * postMean unifUnit π 0, 1]
          else unifPartUtil u [0, 2 * postMean unifUnit π 0, 1])
        (unifPartUtil u [0, 2 * postMean unifUnit π 1 - 1, 1]) := by
  have hu0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ u x := fun x hx => (hu.mem_Icc x hx).1
  have hint : ∀ s, IntegrableOn (π.sig s) (Icc (0:ℝ) 1) := fun s => by
    refine Measure.integrableOn_of_bounded (M := 1) ?_ (π.measurable_sig s).aestronglyMeasurable ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]; exact sig_le_one π s θ
  have hintQ : ∀ s, IntegrableOn (fun θ => π.sig s θ * θ) (Icc (0:ℝ) 1) := fun s =>
    (hint s).mul_continuousOn continuous_id.continuousOn isCompact_Icc
  have hPdef : ∀ s, sigProb unifUnit π s = ∫ θ in Icc (0:ℝ) 1, π.sig s θ := fun s => rfl
  have hMdef : ∀ s, postMean unifUnit π s =
      (∫ θ in Icc (0:ℝ) 1, π.sig s θ * θ) / sigProb unifUnit π s := fun s => by
    simp only [postMean, smul_eq_mul]; rw [div_eq_inv_mul]; rfl
  have bL : ∀ s, sigProb unifUnit π s ^ 2 / 2 ≤ ∫ θ in Icc (0:ℝ) 1, π.sig s θ * θ := fun s => by
    have := bath_left (π.sig s) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) 0 1 zero_le_one
    simp only [sub_zero] at this; rw [hPdef]; exact this
  have bR : ∀ s, sigProb unifUnit π s ^ 2 / 2 ≤
      sigProb unifUnit π s - ∫ θ in Icc (0:ℝ) 1, π.sig s θ * θ := fun s => by
    have := bath_right (π.sig s) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) 0 1 zero_le_one
    simp only [mul_sub, mul_one] at this; rw [integral_sub (hint s) (hintQ s)] at this
    rw [hPdef]; exact this
  have hPsum : sigProb unifUnit π 0 + sigProb unifUnit π 1 = 1 := by
    rw [hPdef, hPdef, ← integral_add (hint 0) (hint 1)]
    have : ∀ θ, π.sig 0 θ + π.sig 1 θ = 1 := fun θ => by simpa [Fin.sum_univ_two] using π.sum_sig θ
    simp only [this]; simp
  have hQsum : (∫ θ in Icc (0:ℝ) 1, π.sig 0 θ * θ) + (∫ θ in Icc (0:ℝ) 1, π.sig 1 θ * θ) = 1 / 2 := by
    rw [← integral_add (hintQ 0) (hintQ 1)]
    have : ∀ θ, π.sig 0 θ * θ + π.sig 1 θ * θ = θ := fun θ => by
      have := π.sum_sig θ; simp only [Fin.sum_univ_two] at this; rw [← add_mul, this, one_mul]
    simp only [this]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  set p1 := sigProb unifUnit π 0
  set p2 := sigProb unifUnit π 1
  set Q1 := ∫ θ in Icc (0:ℝ) 1, π.sig 0 θ * θ
  set Q2 := ∫ θ in Icc (0:ℝ) 1, π.sig 1 θ * θ
  set a := postMean unifUnit π 0 with ha
  set c := postMean unifUnit π 1 with hc
  have hQ1 : Q1 = p1 * a := by rw [ha, hMdef 0]; change Q1 = p1 * (Q1 / p1); field_simp
  have hQ2 : Q2 = p2 * c := by rw [hc, hMdef 1]; change Q2 = p2 * (Q2 / p2); field_simp
  have h1 : p1 ≤ 2 * a := by
    have := bL 0; change p1 ^ 2 / 2 ≤ Q1 at this; rw [hQ1] at this
    have : p1 * p1 ≤ p1 * (2 * a) := by nlinarith
    exact le_of_mul_le_mul_left this hp₁
  have h2 : p2 ≤ 2 * (1 - c) := by
    have := bR 1; change p2 ^ 2 / 2 ≤ p2 - Q2 at this; rw [hQ2] at this
    have : p2 * p2 ≤ p2 * (2 * (1 - c)) := by nlinarith
    exact le_of_mul_le_mul_left this hp₂
  have h1' : p1 ≤ 2 * (1 - a) := by
    have := bR 0; change p1 ^ 2 / 2 ≤ p1 - Q1 at this; rw [hQ1] at this
    have : p1 * p1 ≤ p1 * (2 * (1 - a)) := by nlinarith
    exact le_of_mul_le_mul_left this hp₁
  have hm : p1 * a + p2 * c = 1 / 2 := by rw [← hQ1, ← hQ2]; exact hQsum
  have hu1 := hu0 a ⟨by linarith, by linarith⟩
  have hu2 := hu0 c ⟨by linarith, by linarith⟩
  have key := coreB a c p1 p2 (u a) (u c) hp₁ hp₂ hPsum hm (by linarith) h1 h2 hu1 hu2 hu₁₂
  have hexp : expUtil unifUnit u π = p1 * u a + p2 * u c := by
    simp only [expUtil, Fin.sum_univ_two]; rfl
  rw [hexp]
  refine le_trans key (max_le_max ?_ ?_)
  · split_ifs with hlt
    · simp only [unifPartUtil, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right,
        List.sum_cons, List.sum_nil]
      have e1 : (0 + 2 * a) / 2 = a := by ring
      have e2 : (2 * a + (2 * c - 2 * a)) / 2 = c := by ring
      rw [e1, e2, max_eq_left (by linarith)]
      have := hu0 ((2 * c - 2 * a + 1) / 2) ⟨by linarith, by linarith⟩
      have : 0 ≤ (1 - (2 * c - 2 * a)) * u ((2 * c - 2 * a + 1) / 2) :=
        mul_nonneg (by linarith) this
      nlinarith
    · push Not at hlt
      simp only [unifPartUtil, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right,
        List.sum_cons, List.sum_nil]
      have e1 : (0 + 2 * a) / 2 = a := by ring
      rw [e1, max_eq_right (by linarith)]
      have := hu0 ((2 * a + 1) / 2) ⟨by linarith, by linarith⟩
      have : 0 ≤ (1 - 2 * a) * u ((2 * a + 1) / 2) := mul_nonneg (by linarith) this
      nlinarith
  · simp only [unifPartUtil, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil]
    have e1 : (2 * c - 1 + 1) / 2 = c := by ring
    rw [e1]
    have := hu0 ((0 + (2 * c - 1)) / 2) ⟨by linarith, by linarith⟩
    have : 0 ≤ (2 * c - 1 - 0) * u ((0 + (2 * c - 1)) / 2) := mul_nonneg (by linarith) this
    nlinarith

end T23L32

open ExplainInfoDesign in
theorem solution (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (π : Scheme ℝ 2)
    (hp₁ : 0 < sigProb unifUnit π 0) (hp₂ : 0 < sigProb unifUnit π 1)
    (hμ₁ : postMean unifUnit π 0 ≤ 1 / 2) (hμ₂ : 1 / 2 ≤ postMean unifUnit π 1)
    (hu₁₂ : u (postMean unifUnit π 1) ≤ u (postMean unifUnit π 0)) :
    (2 / 3 : ℝ) * expUtil unifUnit u π ≤
      max (if 2 * postMean unifUnit π 0 < postMean unifUnit π 1 then
            unifPartUtil u [0, 2 * postMean unifUnit π 0,
              2 * postMean unifUnit π 1 - 2 * postMean unifUnit π 0, 1]
          else unifPartUtil u [0, 2 * postMean unifUnit π 0, 1])
        (unifPartUtil u [0, 2 * postMean unifUnit π 1 - 1, 1]) :=
  T23L32.main u hu π hp₁ hp₂ hμ₁ hμ₂ hu₁₂
