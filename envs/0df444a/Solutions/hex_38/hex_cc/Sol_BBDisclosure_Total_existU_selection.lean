-- Prove2me | solution 1 for BBDisclosure.Total.existU_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:21:20.718454+00:00
-- url     : https://prove2.me/submissions/e7a215db-58a0-426b-834a-f824fcd0b7f1

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

-- ===== Bel =====

open BBDisclosure.Stage2 MeasureTheory

namespace BBDLib

lemma bel_mem {h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    bel h q ∈ Set.Icc (0:ℝ) 1 := by
  unfold bel; split_ifs with hh
  · exact hq
  · constructor <;> linarith

lemma bel_mem' {h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hq : q ∈ Set.uIcc (0:ℝ) 1) :
    bel h q ∈ Set.Icc (0:ℝ) 1 := by
  rw [Set.uIcc_of_le zero_le_one] at hq; exact bel_mem h0 h1 hq

/-- integral of `g ∘ bel h` for continuous `g`. -/
lemma int_bel_comp {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ q in (0:ℝ)..1, g (bel h q) = h * g (h / 2) + ∫ q in h..1, g q := by
  have hiA : IntervalIntegrable (fun q => g (bel h q)) volume 0 h := by
    have : IntervalIntegrable (fun _ : ℝ => g (h/2)) volume 0 h := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h0] at hq
    simp [bel, not_lt.2 hq.2]
  have hiB : IntervalIntegrable (fun q => g (bel h q)) volume h 1 := by
    have : IntervalIntegrable g volume h 1 := hg.intervalIntegrable _ _
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h1] at hq
    simp [bel, hq.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hiA hiB]
  have e1 : ∫ q in (0 : ℝ)..h, g (bel h q) = ∫ q in (0 : ℝ)..h, g (h / 2) :=
    intervalIntegral.integral_congr (fun q hq => by
      rw [Set.uIcc_of_le h0] at hq; simp [bel, not_lt.2 hq.2])
  have e2 : ∫ q in h..1, g (bel h q) = ∫ q in h..1, g q :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun q hq => by
      rw [Set.uIoc_of_le h1] at hq; simp [bel, hq.1]))
  rw [e1, e2, intervalIntegral.integral_const]
  simp

lemma intervalIntegrable_bel_comp {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g : ℝ → ℝ)
    (hg : Continuous g) : IntervalIntegrable (fun q => g (bel h q)) volume 0 1 := by
  have hiA : IntervalIntegrable (fun q => g (bel h q)) volume 0 h := by
    have : IntervalIntegrable (fun _ : ℝ => g (h/2)) volume 0 h := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h0] at hq
    simp [bel, not_lt.2 hq.2]
  have hiB : IntervalIntegrable (fun q => g (bel h q)) volume h 1 := by
    have : IntervalIntegrable g volume h 1 := hg.intervalIntegrable _ _
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h1] at hq
    simp [bel, hq.1]
  exact hiA.trans hiB

/-- monotonicity of the belief expectation. -/
lemma int_bel_mono {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g g' : ℝ → ℝ) (hg : Continuous g)
    (hg' : Continuous g') (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≤ g' t) :
    ∫ q in (0:ℝ)..1, g (bel h q) ≤ ∫ q in (0:ℝ)..1, g' (bel h q) := by
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_bel_comp h0 h1 g hg) (intervalIntegrable_bel_comp h0 h1 g' hg')
  intro q hq
  exact hle _ (bel_mem h0 h1 hq)

lemma int_bel_id {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : ∫ q in (0:ℝ)..1, bel h q = 1 / 2 := by
  have := int_bel_comp h0 h1 (fun t => t) continuous_id
  rw [this, integral_id]; ring

lemma int_bel_affine {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (a b : ℝ) :
    ∫ q in (0:ℝ)..1, (a + b * bel h q) = a + b / 2 := by
  have := int_bel_comp h0 h1 (fun t => a + b * t) (by fun_prop)
  rw [this]
  have : ∫ (q : ℝ) in h..1, a + b * q = a * (1 - h) + b * ((1 - h^2)/2) := by
    rw [intervalIntegral.integral_add (f := fun _ => a) (g := fun q => b * q)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp; ring
  rw [this]; ring

/-- the inner expectation as a function of the outer belief. -/
noncomputable def innerE (hb : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  hb * f u (hb / 2) + ∫ t in hb..1, f u t

lemma innerE_cont (hb : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    Continuous (innerE hb f) := by
  unfold innerE
  have h1 : Continuous fun u => f u (hb / 2) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun u => ∫ t in hb..1, f u t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf hb 1
  fun_prop

lemma int2_bel_eq {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) =
      ∫ qa in (0:ℝ)..1, innerE hb f (bel ha qa) := by
  apply intervalIntegral.integral_congr
  intro qa _
  exact int_bel_comp hb0 hb1 (f (bel ha qa)) (hf.comp (continuous_const.prodMk continuous_id))

lemma int2_bel_mono {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (f g : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, f u w ≤ g u w) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) ≤
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, g (bel ha qa) (bel hb qb) := by
  rw [int2_bel_eq ha0 ha1 hb0 hb1 f hf, int2_bel_eq ha0 ha1 hb0 hb1 g hg]
  apply int_bel_mono ha0 ha1 _ _ (innerE_cont hb f hf) (innerE_cont hb g hg)
  intro u hu
  have e1 := int_bel_comp hb0 hb1 (f u) (hf.comp (continuous_const.prodMk continuous_id))
  have e2 := int_bel_comp hb0 hb1 (g u) (hg.comp (continuous_const.prodMk continuous_id))
  unfold innerE
  rw [← e1, ← e2]
  exact int_bel_mono hb0 hb1 _ _ (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) (fun t ht => hle u hu t ht)

/-- expectation of an affine function of both beliefs. -/
lemma int2_bel_affine {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (a b d : ℝ) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb) =
      a + b / 2 + d / 2 := by
  have : ∀ qa, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb) =
      (a + d / 2) + b * bel ha qa := by
    intro qa; rw [int_bel_affine hb0 hb1]; ring
  simp_rw [this]; rw [int_bel_affine ha0 ha1]; ring

end BBDLib

-- ===== Turf =====

open BBDisclosure.Stage2

namespace BBDLib

noncomputable def po (L K : ℝ) : ℝ := max ((K + 2 * L) / 3) (K - 2 * L)
noncomputable def pn (L K : ℝ) : ℝ := max 0 ((4 * L - K) / 3)
noncomputable def ro (L K : ℝ) : ℝ := po L K * min L ((K + 2 * L) / 6)
noncomputable def rn (L K : ℝ) : ℝ := pn L K * max 0 ((4 * L - K) / 6)

lemma clamp_eq {L t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L) : min L (max 0 t) = t := by
  rw [max_eq_right h0, min_eq_right h1]

/-- Uniqueness of the Nash equilibrium of a turf price game. The incumbent charges `a`, the
poacher `b`; the incumbent's demand is `min L (max 0 ((K + b - a) / 2))` on a segment of length
`L`. If `0 ≤ K < 4L`, the only equilibrium in nonnegative prices is the interior one. -/
lemma turf_unique (K L a b : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) (hK : K < 4 * L) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = (K + 2 * L) / 3 ∧ b = (4 * L - K) / 3 := by
  set z := (K + b - a) / 2 with hz
  -- Case 1: z ≤ 0
  rcases le_or_gt z 0 with hz0 | hz0
  · exfalso
    have hD : min L (max 0 z) = 0 := by rw [max_eq_left hz0, min_eq_right hL.le]
    rcases lt_or_ge 0 (K + b) with hKb | hKb
    · have h := hA ((K + b) / 2) (by linarith)
      rw [hD, mul_zero] at h
      rcases le_total ((K + b - (K + b) / 2) / 2) L with h1 | h1
      · rw [clamp_eq (by linarith) h1] at h
        nlinarith
      · rw [max_eq_right (by linarith), min_eq_left h1] at h
        nlinarith
    · have hK0' : K = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have h := hB L hL.le
      rw [hD, hb0, zero_mul] at h
      have : min L (max 0 ((K + L - a) / 2)) ≤ L / 2 := by
        apply min_le_of_right_le
        apply max_le (by linarith)
        rw [hK0']; linarith
      nlinarith
  -- Case 2: z ≥ L
  rcases le_or_gt L z with hzL | hzL
  · exfalso
    have hD : min L (max 0 z) = L := by rw [max_eq_right (by linarith), min_eq_left hzL]
    rcases lt_or_ge 0 (a + 2 * L - K) with h2 | h2
    · have h := hB ((a + 2 * L - K) / 2) (by linarith)
      rw [hD, sub_self, mul_zero] at h
      have : min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2)) < L := by
        apply min_lt_of_right_lt
        apply max_lt hL
        linarith
      have : 0 < (a + 2 * L - K) / 2 * (L - min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2))) := by
        apply mul_pos (by linarith) (by linarith)
      linarith
    · -- a ≤ K - 2L; the incumbent gains by charging K/2
      have h := hA (K / 2) (by linarith)
      rw [hD] at h
      have hge : min L (K / 4) ≤ min L (max 0 ((K + b - K / 2) / 2)) := by
        apply min_le_min (le_refl _)
        apply le_max_of_le_right
        linarith
      have h3 : K / 2 * min L (K / 4) ≤ a * L := by
        have := mul_le_mul_of_nonneg_left hge (show 0 ≤ K / 2 by linarith)
        linarith
      rcases le_total L (K / 4) with h4 | h4
      · rw [min_eq_left h4] at h3
        nlinarith
      · rw [min_eq_right h4] at h3
        nlinarith [sq_nonneg (K - 4 * L)]
  -- Case 3: interior
  have hD : min L (max 0 z) = z := clamp_eq hz0.le hzL.le
  rw [hD] at hA hB
  set m := min z (L - z) with hm
  have hm0 : 0 < m := lt_min hz0 (by linarith)
  have hmz : m ≤ z := min_le_left _ _
  have hmL : m ≤ L - z := min_le_right _ _
  -- incumbent first-order condition
  have hFA : K + b - 2 * a = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(K + b - 2 * a))) / 4 with hd
      have e1 : min m (-(K + b - 2 * a)) ≤ m := min_le_left _ _
      have e2 : min m (-(K + b - 2 * a)) ≤ -(K + b - 2 * a) := min_le_right _ _
      have e3 : 0 < min m (-(K + b - 2 * a)) := lt_min hm0 (by linarith)
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(K + b - 2 * a) + d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (K + b - 2 * a)) / 4 with hd
      have e1 : min m (K + b - 2 * a) ≤ m := min_le_left _ _
      have e2 : min m (K + b - 2 * a) ≤ K + b - 2 * a := min_le_right _ _
      have e3 : 0 < min m (K + b - 2 * a) := lt_min hm0 hpos
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((K + b - 2 * a) - d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  -- poacher first-order condition
  have hFB : 2 * L - K + a - 2 * b = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(2 * L - K + a - 2 * b))) / 4 with hd
      have e1 : min m (-(2 * L - K + a - 2 * b)) ≤ m := min_le_left _ _
      have e2 : min m (-(2 * L - K + a - 2 * b)) ≤ -(2 * L - K + a - 2 * b) := min_le_right _ _
      have e3 : 0 < min m (-(2 * L - K + a - 2 * b)) := lt_min hm0 (by linarith)
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(2 * L - K + a - 2 * b) + d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (2 * L - K + a - 2 * b)) / 4 with hd
      have e1 : min m (2 * L - K + a - 2 * b) ≤ m := min_le_left _ _
      have e2 : min m (2 * L - K + a - 2 * b) ≤ 2 * L - K + a - 2 * b := min_le_right _ _
      have e3 : 0 < min m (2 * L - K + a - 2 * b) := lt_min hm0 hpos
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((2 * L - K + a - 2 * b) - d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  constructor <;> linarith

open BBDisclosure.Stage2


lemma turf_unique_corner (K L a b : ℝ) (hL : 0 < L) (hK : 4 * L ≤ K) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = K - 2 * L ∧ b = 0 := by
  set z := (K + b - a) / 2 with hz
  rcases le_or_gt z 0 with hz0 | hz0
  · exfalso
    have hD : min L (max 0 z) = 0 := by rw [max_eq_left hz0, min_eq_right hL.le]
    have h := hA ((K + b) / 2) (by linarith)
    rw [hD, mul_zero] at h
    rcases le_total ((K + b - (K + b) / 2) / 2) L with h1 | h1
    · rw [clamp_eq (by linarith) h1] at h
      nlinarith
    · rw [max_eq_right (by linarith), min_eq_left h1] at h
      nlinarith
  rcases le_or_gt L z with hzL | hzL
  · have hD : min L (max 0 z) = L := by rw [max_eq_right (by linarith), min_eq_left hzL]
    -- poacher: a ≤ K - 2L
    have haK : a ≤ K - 2 * L := by
      by_contra hcon
      push Not at hcon
      have h := hB ((a + 2 * L - K) / 2) (by linarith)
      rw [hD, sub_self, mul_zero] at h
      have : min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2)) < L := by
        apply min_lt_of_right_lt
        apply max_lt hL
        linarith
      have : 0 < (a + 2 * L - K) / 2 * (L - min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2))) := by
        apply mul_pos (by linarith) (by linarith)
      linarith
    -- incumbent: a ≥ K + b - 2L
    have h := hA (K + b - 2 * L) (by linarith)
    rw [hD] at h
    rw [show (K + b - (K + b - 2 * L)) / 2 = L by ring, max_eq_right hL.le, min_self] at h
    have : K + b - 2 * L ≤ a := le_of_mul_le_mul_right h hL
    constructor <;> linarith
  -- interior
  have hD : min L (max 0 z) = z := clamp_eq hz0.le hzL.le
  rw [hD] at hA hB
  set m := min z (L - z) with hm
  have hm0 : 0 < m := lt_min hz0 (by linarith)
  have hmz : m ≤ z := min_le_left _ _
  have hmL : m ≤ L - z := min_le_right _ _
  have hFA : K + b - 2 * a = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(K + b - 2 * a))) / 4 with hd
      have e1 : min m (-(K + b - 2 * a)) ≤ m := min_le_left _ _
      have e2 : min m (-(K + b - 2 * a)) ≤ -(K + b - 2 * a) := min_le_right _ _
      have e3 : 0 < min m (-(K + b - 2 * a)) := lt_min hm0 (by linarith)
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(K + b - 2 * a) + d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (K + b - 2 * a)) / 4 with hd
      have e1 : min m (K + b - 2 * a) ≤ m := min_le_left _ _
      have e2 : min m (K + b - 2 * a) ≤ K + b - 2 * a := min_le_right _ _
      have e3 : 0 < min m (K + b - 2 * a) := lt_min hm0 hpos
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((K + b - 2 * a) - d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  have hFB : 2 * L - K + a - 2 * b = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(2 * L - K + a - 2 * b))) / 4 with hd
      have e1 : min m (-(2 * L - K + a - 2 * b)) ≤ m := min_le_left _ _
      have e2 : min m (-(2 * L - K + a - 2 * b)) ≤ -(2 * L - K + a - 2 * b) := min_le_right _ _
      have e3 : 0 < min m (-(2 * L - K + a - 2 * b)) := lt_min hm0 (by linarith)
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(2 * L - K + a - 2 * b) + d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (2 * L - K + a - 2 * b)) / 4 with hd
      have e1 : min m (2 * L - K + a - 2 * b) ≤ m := min_le_left _ _
      have e2 : min m (2 * L - K + a - 2 * b) ≤ 2 * L - K + a - 2 * b := min_le_right _ _
      have e3 : 0 < min m (2 * L - K + a - 2 * b) := lt_min hm0 hpos
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((2 * L - K + a - 2 * b) - d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  constructor <;> linarith

/-- Full characterization of the turf game's Nash equilibrium. -/
lemma turf_char (K L a b : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = po L K ∧ b = pn L K := by
  unfold po pn
  rcases lt_or_ge K (4 * L) with hK | hK
  · obtain ⟨h1, h2⟩ := turf_unique K L a b hL hK0 hK ha hb hA hB
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := turf_unique_corner K L a b hL hK ha hb hA hB
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨h1, h2⟩

lemma po_nonneg {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) : 0 ≤ po L K :=
  le_max_of_le_left (by linarith)
lemma pn_nonneg (L K : ℝ) : 0 ≤ pn L K := le_max_left _ _

lemma demand_at (L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K) :
    min L (max 0 ((K + pn L K - po L K) / 2)) = min L ((K + 2 * L) / 6) := by
  unfold po pn
  rcases le_total K (4 * L) with h | h
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = (K + 2 * L) / 3 := max_eq_left (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = (4 * L - K) / 3 := max_eq_right (by linarith)
    rw [e1, e2]
    rw [show (K + (4 * L - K) / 3 - (K + 2 * L) / 3) / 2 = (K + 2 * L) / 6 by ring,
      max_eq_right (by linarith)]
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = K - 2 * L := max_eq_right (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = 0 := max_eq_left (by linarith)
    rw [e1, e2]
    rw [show (K + 0 - (K - 2 * L)) / 2 = L by ring, max_eq_right hL.le,
      min_eq_left (show L ≤ (K + 2 * L) / 6 by linarith), min_self]

/-- `(po, pn)` is a Nash equilibrium of the turf game. -/
lemma turf_ne (K L : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) :
    (∀ a', 0 ≤ a' → a' * min L (max 0 ((K + pn L K - a') / 2)) ≤
      po L K * min L (max 0 ((K + pn L K - po L K) / 2))) ∧
    (∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - po L K) / 2))) ≤
      pn L K * (L - min L (max 0 ((K + pn L K - po L K) / 2)))) := by
  rw [demand_at L K hL hK0]
  unfold po pn
  rcases le_total K (4 * L) with h | h
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = (K + 2 * L) / 3 := max_eq_left (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = (4 * L - K) / 3 := max_eq_right (by linarith)
    rw [e1, e2, min_eq_right (show (K + 2 * L) / 6 ≤ L by linarith)]
    constructor
    · intro a' ha'
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right L (max 0 ((K + (4 * L - K) / 3 - a') / 2))) ha'
      have h3 : a' * max 0 ((K + (4 * L - K) / 3 - a') / 2) ≤
          (K + 2 * L) / 3 * ((K + 2 * L) / 6) := by
        rcases le_total ((K + (4 * L - K) / 3 - a') / 2) 0 with h3 | h3
        · rw [max_eq_left h3]; nlinarith
        · rw [max_eq_right h3]; nlinarith [sq_nonneg (a' - (K + 2 * L) / 3)]
      linarith
    · intro b' hb'
      have h1 : L - min L (max 0 ((K + b' - (K + 2 * L) / 3) / 2)) ≤
          max 0 (L - (K + b' - (K + 2 * L) / 3) / 2) := by
        rcases le_total L (max 0 ((K + b' - (K + 2 * L) / 3) / 2)) with h4 | h4
        · rw [min_eq_left h4]; simp
        · rw [min_eq_right h4]
          apply le_max_of_le_right
          have := le_max_right 0 ((K + b' - (K + 2 * L) / 3) / 2)
          linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hb'
      have h3 : b' * max 0 (L - (K + b' - (K + 2 * L) / 3) / 2) ≤
          (4 * L - K) / 3 * (L - (K + 2 * L) / 6) := by
        rcases le_total (L - (K + b' - (K + 2 * L) / 3) / 2) 0 with h3 | h3
        · rw [max_eq_left h3]; nlinarith
        · rw [max_eq_right h3]; nlinarith [sq_nonneg (b' - (4 * L - K) / 3)]
      linarith
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = K - 2 * L := max_eq_right (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = 0 := max_eq_left (by linarith)
    rw [e1, e2, min_eq_left (show L ≤ (K + 2 * L) / 6 by linarith)]
    constructor
    · intro a' ha'
      rcases le_total a' (K - 2 * L) with h3 | h3
      · have : a' * min L (max 0 ((K + 0 - a') / 2)) ≤ a' * L :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ha'
        nlinarith
      · have h2 := mul_le_mul_of_nonneg_left
          (min_le_right L (max 0 ((K + 0 - a') / 2))) ha'
        have h5 : a' * max 0 ((K + 0 - a') / 2) ≤ (K - 2 * L) * L := by
          rcases le_total ((K + 0 - a') / 2) 0 with h4 | h4
          · rw [max_eq_left h4]; nlinarith
          · rw [max_eq_right h4]; nlinarith
        linarith
    · intro b' hb'
      rw [show (K + b' - (K - 2 * L)) / 2 = L + b' / 2 by ring, max_eq_right (by linarith),
        min_eq_left (by linarith)]
      simp

end BBDLib

-- ===== Model =====

open BBDisclosure.Stage2

namespace BBDLib

lemma xaTurf_eq (x1 a b u w : ℝ) :
    xaTurf x1 a b u w = min x1 (max 0 (((1 + u - w) + b - a) / 2)) := by
  unfold xaTurf; rw [show (1 + b - a + u - w) / 2 = ((1 + u - w) + b - a) / 2 by ring]

lemma one_sub_xbTurf (x1 a b u w : ℝ) (hx : x1 ≤ 1) :
    1 - xbTurf x1 a b u w = min (1 - x1) (max 0 (((1 + w - u) + a - b) / 2)) := by
  unfold xbTurf
  rw [show ((1 + w - u) + a - b) / 2 = 1 - (1 + b - a + u - w) / 2 by ring]
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma nashA_char (x1 u w : ℝ) (p : ℝ × ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w)
    (h : IsTurfNashA x1 u w p) : p = (po x1 (1 + u - w), pn x1 (1 + u - w)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := turf_char (1 + u - w) x1 p.1 p.2 hx hK0 h1 h2
    (fun a' ha' => by have := h3 a' ha'; simpa [revAturfA, xaTurf_eq] using this)
    (fun b' hb' => by have := h4 b' hb'; simpa [revBturfA, xaTurf_eq] using this)
  exact Prod.ext this.1 this.2

lemma nashB_char (x1 u w : ℝ) (p : ℝ × ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u)
    (h : IsTurfNashB x1 u w p) : p = (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  have := turf_char (1 + w - u) (1 - x1) p.2 p.1 (by linarith) hK0 h2 h1
    (fun a' ha' => by have := h4 a' ha'; simpa [revBturfB, one_sub_xbTurf _ _ _ _ _ hx.le] using this)
    (fun b' hb' => by
      have := h3 b' hb'; simpa [revAturfB, hy, one_sub_xbTurf _ _ _ _ _ hx.le] using this)
  exact Prod.ext this.2 this.1

lemma nashA_exists (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    IsTurfNashA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) := by
  obtain ⟨hA, hB⟩ := turf_ne (1 + u - w) x1 hx hK0
  refine ⟨po_nonneg hx.le hK0, pn_nonneg _ _, ?_, ?_⟩
  · intro a' ha'; have := hA a' ha'; simpa [revAturfA, xaTurf_eq] using this
  · intro b' hb'; have := hB b' hb'; simpa [revBturfA, xaTurf_eq] using this

lemma nashB_exists (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    IsTurfNashB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) := by
  obtain ⟨hA, hB⟩ := turf_ne (1 + w - u) (1 - x1) (by linarith) hK0
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  refine ⟨pn_nonneg _ _, po_nonneg (by linarith) hK0, ?_, ?_⟩
  · intro b' hb'; have := hB b' hb'
    simpa [revAturfB, hy, one_sub_xbTurf _ _ _ _ _ hx.le] using this
  · intro a' ha'; have := hA a' ha'
    simpa [revBturfB, one_sub_xbTurf _ _ _ _ _ hx.le] using this

lemma poacher_share (L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K) :
    L - min L ((K + 2 * L) / 6) = max 0 ((4 * L - K) / 6) := by
  rcases le_total ((K + 2 * L) / 6) L with h | h
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring

lemma revAA_val (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    revAturfA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) = ro x1 (1 + u - w) := by
  unfold revAturfA ro; rw [xaTurf_eq]; simp only
  rw [demand_at _ _ hx hK0]

lemma revBA_val (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    revBturfA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) = rn x1 (1 + u - w) := by
  unfold revBturfA rn; rw [xaTurf_eq]; simp only
  rw [demand_at _ _ hx hK0, poacher_share _ _ hx hK0]

lemma revBB_val (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    revBturfB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) =
      ro (1 - x1) (1 + w - u) := by
  unfold revBturfB ro; rw [one_sub_xbTurf _ _ _ _ _ hx.le]; simp only
  rw [demand_at _ _ (by linarith) hK0]

lemma revAB_val (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    revAturfB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) =
      rn (1 - x1) (1 + w - u) := by
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  unfold revAturfB rn; rw [hy, one_sub_xbTurf _ _ _ _ _ hx.le]; simp only
  rw [demand_at _ _ (by linarith) hK0, poacher_share _ _ (by linarith) hK0]

end BBDLib

-- ===== Phi =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma po_cont : Continuous (fun p : ℝ × ℝ => po p.1 p.2) := by unfold po; fun_prop
lemma pn_cont : Continuous (fun p : ℝ × ℝ => pn p.1 p.2) := by unfold pn; fun_prop

lemma pn_ge (L K : ℝ) : (4 * L - K) / 3 ≤ pn L K := le_max_right _ _
lemma po_ge (L K : ℝ) : (K + 2 * L) / 3 ≤ po L K := le_max_left _ _
lemma pn_le {L K : ℝ} (hL : L ≤ 1 / 2) (hK : K ≤ 2) : pn L K ≤ (2 - K) / 3 :=
  max_le (by linarith) (by linarith)

/-- generic lower bound of a double belief-integral by an affine function. -/
lemma int2_ge {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hF : ∀ qa ∈ Set.uIcc (0:ℝ) 1, ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qa qb = f (bel ha qa) (bel hb qb))
    (a b d : ℝ) (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, a + b * u + d * w ≤ f u w) :
    a + b / 2 + d / 2 ≤ ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb := by
  have e : ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb =
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) := by
    apply intervalIntegral.integral_congr; intro qa hqa
    apply intervalIntegral.integral_congr; intro qb hqb
    exact hF qa hqa qb hqb
  rw [e, ← int2_bel_affine ha0 ha1 hb0 hb1 a b d]
  exact int2_bel_mono ha0 ha1 hb0 hb1 (fun u w => a + b * u + d * w) f (by fun_prop) hf hle

lemma int2_le {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hF : ∀ qa ∈ Set.uIcc (0:ℝ) 1, ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qa qb = f (bel ha qa) (bel hb qb))
    (a b d : ℝ) (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, f u w ≤ a + b * u + d * w) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb ≤ a + b / 2 + d / 2 := by
  have e : ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb =
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) := by
    apply intervalIntegral.integral_congr; intro qa hqa
    apply intervalIntegral.integral_congr; intro qb hqb
    exact hF qa hqa qb hqb
  rw [e, ← int2_bel_affine ha0 ha1 hb0 hb1 a b d]
  exact int2_bel_mono ha0 ha1 hb0 hb1 f (fun u w => a + b * u + d * w) hf (by fun_prop) hle

/-! Pointwise price identification under beliefs in [0,1]. -/

lemma σA_eq {x : ℝ} (hx : 0 < x) (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    σA u w = (po x (1 + u - w), pn x (1 + u - w)) :=
  nashA_char x u w _ hx (by linarith [hu.1, hw.2]) (hN u hu w hw)

lemma σB_eq {x : ℝ} (hx : x < 1) (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    σB u w = (pn (1 - x) (1 + w - u), po (1 - x) (1 + w - u)) :=
  nashB_char x u w _ hx (by linarith [hu.2, hw.1]) (hN u hu w hw)

/-! The four expected-surplus terms (generic in the thresholds `h1` (about A) and `h2` (about B)). -/

section surplus
variable {x h1 h2 : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (h10 : 0 ≤ h1) (h11 : h1 ≤ 1)
  (h20 : 0 ≤ h2) (h21 : h2 ≤ 1)

include hx0 h10 h11 h20 h21 in
/-- `E(q̃_bn − p_bn) ≥ 1/6` when `x ≤ 1/2`. -/
lemma surBn_ge (hx : x ≤ 1 / 2) (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    1 / 6 ≤ ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2) := by
  have := int2_ge h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - pn x (1 + u - w)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-1 / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := pn_le (L := x) (K := 1 + u - w) hx (by linarith [hu.2, hw.1])
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
lemma surAn_le (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1) ≤ -1 / 2 + 4 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - pn (1 - x) (1 + w - u)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(3 - 4 * x) / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := pn_ge (1 - x) (1 + w - u)
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
lemma surBo_le (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σB (bel h1 qa) (bel h2 qb)).2) ≤ -1 / 2 + 2 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σB (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - po (1 - x) (1 + w - u)) (by
      have := po_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(3 - 2 * x) / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := po_ge (1 - x) (1 + w - u)
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
/-- `E(q̃_an − p_an) ≥ 1/6` when `x ≥ 1/2`. -/
lemma surAn_ge (hx : 1 / 2 ≤ x) (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    1 / 6 ≤ ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1) := by
  have := int2_ge h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - pn (1 - x) (1 + w - u)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-1 / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := pn_le (L := 1 - x) (K := 1 + w - u) (by linarith) (by linarith [hu.1, hw.2])
      linarith)
  linarith

include hx0 h10 h11 h20 h21 in
lemma surBn_le (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2) ≤ -1 / 2 + 4 * (1 - x) / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - pn x (1 + u - w)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(4 * x - 1) / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := pn_ge x (1 + u - w)
      linarith)
  linarith

include hx0 h10 h11 h20 h21 in
lemma surAo_le (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σA (bel h1 qa) (bel h2 qb)).1) ≤ 1 / 6 - 2 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σA (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - po x (1 + u - w)) (by
      have := po_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(1 + 2 * x) / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := po_ge x (1 + u - w)
      linarith)
  linarith

end surplus

/-! Φ bounds for uniform disclosure. -/

lemma phiU_lower {c x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (e : ProfileU)
    (he : IsStage2EqU c x e) (pa1 pb1 : ℝ) :
    2 / 3 - 4 * x / 3 + pb1 - pa1 ≤ lhs6 e pa1 x - rhs6 e pb1 x := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  have hx1 : x < 1 := by linarith
  have e1 := surBn_ge hx0 ha0 ha1 hb0 hb1 hx e.σA hNA
  have e2 := surAn_le hx1 ha0 ha1 hb0 hb1 e.σB hNB
  have e3 := surBo_le hx1 ha0 ha1 hb0 hb1 e.σB hNB
  unfold lhs6 rhs6 EsurBnU EsurAnU EsurBoU
  have m1 := le_max_left (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σA (bel e.qa qa) (bel e.qb qb)).2)) (-x + EsurAoU e)
  have m2 : max (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σB (bel e.qa qa) (bel e.qb qb)).1))
      (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σB (bel e.qa qa) (bel e.qb qb)).2)) ≤ -1 / 2 + x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

lemma phiU_upper {c x : ℝ} (hx1 : x < 1) (hx : 1 / 2 ≤ x) (e : ProfileU)
    (he : IsStage2EqU c x e) (pa1 pb1 : ℝ) :
    lhs6 e pa1 x - rhs6 e pb1 x ≤ 2 / 3 - 4 * x / 3 + pb1 - pa1 := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  have hx0 : 0 < x := by linarith
  have e1 := surAn_ge hx1 ha0 ha1 hb0 hb1 hx e.σB hNB
  have e2 := surBn_le hx0 ha0 ha1 hb0 hb1 e.σA hNA
  have e3 := surAo_le hx0 ha0 ha1 hb0 hb1 e.σA hNA
  unfold lhs6 rhs6 EsurBnU EsurAoU EsurAnU
  have m1 := le_max_left (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σB (bel e.qa qa) (bel e.qb qb)).1)) (-(1 - x) + EsurBoU e)
  have m2 : max (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σA (bel e.qa qa) (bel e.qb qb)).2))
      (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σA (bel e.qa qa) (bel e.qb qb)).1)) ≤ -1 / 6 - x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

/-! Φ bounds for BBD. -/

lemma phiB_lower {c x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (e : ProfileBBD)
    (he : IsStage2EqBBD c x e) (pa1 pb1 : ℝ) :
    2 / 3 - 4 * x / 3 + pb1 - pa1 ≤ lhs15 e pa1 x - rhs15 e pb1 x := by
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB, -⟩ := he
  have hx1 : x < 1 := by linarith
  have e1 := surBn_ge hx0 hao0 hao1 hbn0 hbn1 hx e.σA hNA
  have e2 := surAn_le hx1 han0 han1 hbo0 hbo1 e.σB hNB
  have e3 := surBo_le hx1 han0 han1 hbo0 hbo1 e.σB hNB
  unfold lhs15 rhs15 EsurBn EsurAn EsurBo
  have m1 := le_max_left (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbn qb - (e.σA (bel e.qao qa) (bel e.qbn qb)).2)) (-x + EsurAo e)
  have m2 : max (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qan qa - (e.σB (bel e.qan qa) (bel e.qbo qb)).1))
      (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbo qb - (e.σB (bel e.qan qa) (bel e.qbo qb)).2)) ≤ -1 / 2 + x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

lemma phiB_upper {c x : ℝ} (hx1 : x < 1) (hx : 1 / 2 ≤ x) (e : ProfileBBD)
    (he : IsStage2EqBBD c x e) (pa1 pb1 : ℝ) :
    lhs15 e pa1 x - rhs15 e pb1 x ≤ 2 / 3 - 4 * x / 3 + pb1 - pa1 := by
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB, -⟩ := he
  have hx0 : 0 < x := by linarith
  have e1 := surAn_ge hx1 han0 han1 hbo0 hbo1 hx e.σB hNB
  have e2 := surBn_le hx0 hao0 hao1 hbn0 hbn1 e.σA hNA
  have e3 := surAo_le hx0 hao0 hao1 hbn0 hbn1 e.σA hNA
  unfold lhs15 rhs15 EsurBn EsurAo EsurAn
  have m1 := le_max_left (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qan qa - (e.σB (bel e.qan qa) (bel e.qbo qb)).1)) (-(1 - x) + EsurBo e)
  have m2 : max (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbn qb - (e.σA (bel e.qao qa) (bel e.qbn qb)).2))
      (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qao qa - (e.σA (bel e.qao qa) (bel e.qbn qb)).1)) ≤ -1 / 6 - x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

end BBDLib

-- ===== Thr =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma ro_int {L K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 4 * L) : ro L K = (K + 2 * L) ^ 2 / 18 := by
  unfold ro po
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring

lemma rn_int {L K : ℝ} (hK : K ≤ 4 * L) : rn L K = (4 * L - K) ^ 2 / 18 := by
  unfold rn pn
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma ro_corner {L K : ℝ} (hK : 4 * L ≤ K) : ro L K = L * (K - 2 * L) := by
  unfold ro po
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

lemma rn_corner {L K : ℝ} (hK : 4 * L ≤ K) : rn L K = 0 := by
  unfold rn pn
  rw [max_eq_left (by linarith)]; ring

lemma ro_cont : Continuous (fun p : ℝ × ℝ => ro p.1 p.2) := by unfold ro po; fun_prop
lemma rn_cont : Continuous (fun p : ℝ × ℝ => rn p.1 p.2) := by unfold rn pn; fun_prop

/-- the owner's revenue is increasing in `K` with slope at most `L`. -/
lemma ro_lip {L K0 K : ℝ} (hL : 0 < L) (h0 : 0 ≤ K0) (h : K0 ≤ K) :
    0 ≤ ro L K - ro L K0 ∧ ro L K - ro L K0 ≤ L * (K - K0) := by
  rcases le_total K (4 * L) with h1 | h1
  · rw [ro_int (by linarith) h1, ro_int h0 (by linarith)]
    constructor <;> nlinarith
  · rw [ro_corner h1]
    rcases le_total K0 (4 * L) with h2 | h2
    · rw [ro_int h0 h2]; constructor <;> nlinarith
    · rw [ro_corner h2]; constructor <;> nlinarith

/-- the poacher's revenue is decreasing in `K` with slope at most `4L/9`. -/
lemma rn_lip {L K0 K : ℝ} (hL : 0 < L) (h0 : 0 ≤ K0) (h : K0 ≤ K) :
    0 ≤ rn L K0 - rn L K ∧ rn L K0 - rn L K ≤ 4 * L / 9 * (K - K0) := by
  rcases le_total K (4 * L) with h1 | h1
  · rw [rn_int h1, rn_int (by linarith)]
    constructor <;> nlinarith
  · rw [rn_corner h1]
    rcases le_total K0 (4 * L) with h2 | h2
    · rw [rn_int h2]; constructor <;> nlinarith
    · rw [rn_corner h2]; constructor <;> nlinarith

/-- A threshold best response is bounded below: if the gain `V q - V (h/2)` grows at most at
rate `M`, then `h < 1` forces `2 cost ≤ M h`. -/
lemma thr_lower {h cost M : ℝ} (V : ℝ → ℝ) (hM : 0 < M) (hcost : 0 < cost)
    (h0 : 0 ≤ h) (hbr : ∀ q ∈ Set.Icc (0 : ℝ) 1, h < q → V (h / 2) ≤ V q - cost)
    (hlip : ∀ q ∈ Set.Icc (0 : ℝ) 1, h < q → V q - V (h / 2) ≤ M * (q - h / 2)) :
    h < 1 → 2 * cost ≤ M * h := by
  intro h1
  by_contra hcon
  push Not at hcon
  set t := min ((1 - h) / 2) ((2 * cost - M * h) / (4 * M)) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by apply div_pos <;> linarith)
  have ht1 : t ≤ (1 - h) / 2 := min_le_left _ _
  have ht2 : t ≤ (2 * cost - M * h) / (4 * M) := min_le_right _ _
  have hq : h + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e1 := hbr (h + t) hq (by linarith)
  have e2 := hlip (h + t) hq (by linarith)
  have : t * (4 * M) ≤ 2 * cost - M * h := by rwa [le_div_iff₀ (by positivity)] at ht2
  nlinarith

/-- Root identification: if the gain is the quadratic `A q² + B q + C` on `[h/2, 1]`, `0 < h`,
and full disclosure would be profitable at `h = 1`, then `(3A/4) h² + (B/2) h = cost`. -/
lemma thr_quad {h cost A B C : ℝ} (V : ℝ → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpos : 0 < h) (h1 : h ≤ 1)
    (hV : ∀ q ∈ Set.Icc (h / 2) 1, V q = A * q ^ 2 + B * q + C)
    (hbr : ∀ q ∈ Set.Icc (0 : ℝ) 1, (h < q → V (h / 2) ≤ V q - cost) ∧
      (q < h → V q - cost ≤ V (h / 2)))
    (hone : cost < 3 * A / 4 + B / 2) :
    3 * A / 4 * h ^ 2 + B / 2 * h = cost := by
  have hVh2 := hV (h / 2) ⟨le_refl _, by linarith⟩
  have hM : 0 < 2 * A + B + 1 := by linarith
  have key1 : h < 1 → cost ≤ 3 * A / 4 * h ^ 2 + B / 2 * h := by
    intro hh
    by_contra hcon
    push Not at hcon
    set δ := cost - (3 * A / 4 * h ^ 2 + B / 2 * h) with hδ
    have hδ0 : 0 < δ := by linarith
    set t := min (1 - h) (δ / (2 * (2 * A + B + 1))) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by positivity)
    have ht1 : t ≤ 1 - h := min_le_left _ _
    have ht2 : t ≤ δ / (2 * (2 * A + B + 1)) := min_le_right _ _
    have h3 := (hbr (h + t) ⟨by linarith, by linarith⟩).1 (by linarith)
    rw [hV (h + t) ⟨by linarith, by linarith⟩, hVh2] at h3
    have h4 : t * (2 * (2 * A + B + 1)) ≤ δ := by
      rwa [le_div_iff₀ (by positivity)] at ht2
    have : A * (2 * h + t) ≤ 2 * A := by nlinarith
    nlinarith
  have key2 : 3 * A / 4 * h ^ 2 + B / 2 * h ≤ cost := by
    by_contra hcon
    push Not at hcon
    set δ := (3 * A / 4 * h ^ 2 + B / 2 * h) - cost with hδ
    have hδ0 : 0 < δ := by linarith
    set t := min (h / 2) (δ / (2 * (2 * A + B + 1))) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by positivity)
    have ht1 : t ≤ h / 2 := min_le_left _ _
    have ht2 : t ≤ δ / (2 * (2 * A + B + 1)) := min_le_right _ _
    have h3 := (hbr (h - t) ⟨by linarith, by linarith⟩).2 (by linarith)
    rw [hV (h - t) ⟨by linarith, by linarith⟩, hVh2] at h3
    have h4 : t * (2 * (2 * A + B + 1)) ≤ δ := by
      rwa [le_div_iff₀ (by positivity)] at ht2
    have : A * (2 * h - t) ≤ 2 * A := by nlinarith
    nlinarith
  rcases eq_or_lt_of_le h1 with ho | hlt
  · exfalso; rw [ho] at key2; linarith
  · exact le_antisymm key2 (key1 hlt)

lemma int_bel_quad {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (a b d : ℝ) :
    ∫ q in (0:ℝ)..1, (a + b * bel h q + d * bel h q ^ 2) = a + b / 2 + d * (1 / 3 - h ^ 3 / 12) := by
  have := int_bel_comp h0 h1 (fun t => a + b * t + d * t ^ 2) (by fun_prop)
  rw [this]
  have : ∫ (q : ℝ) in h..1, a + b * q + d * q ^ 2 =
      a * (1 - h) + b * ((1 - h ^ 2) / 2) + d * ((1 - h ^ 3) / 3) := by
    rw [intervalIntegral.integral_add (f := fun q => a + b * q) (g := fun q => d * q ^ 2)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_add (f := fun _ => a) (g := fun q => b * q)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, intervalIntegral.integral_const]
    simp; ring
  rw [this]; ring

end BBDLib

-- ===== ThrU =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma bel_ge_half {h q : ℝ} (h0 : 0 ≤ h) (hq : q ∈ Set.uIcc (0:ℝ) 1) : h / 2 ≤ bel h q := by
  rw [Set.uIcc_of_le zero_le_one] at hq
  unfold bel; split_ifs with hh <;> linarith

/-- difference of two belief-integrals of continuous functions is bounded by a pointwise bound. -/
lemma int_bel_sub_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g1 g0 : ℝ → ℝ) (hg1 : Continuous g1)
    (hg0 : Continuous g0) (M : ℝ) (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, g1 t - g0 t ≤ M) :
    (∫ q in (0:ℝ)..1, g1 (bel h q)) - ∫ q in (0:ℝ)..1, g0 (bel h q) ≤ M := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_bel_comp h0 h1 g1 hg1)
    (intervalIntegrable_bel_comp h0 h1 g0 hg0)]
  have := int_bel_mono h0 h1 (fun t => g1 t - g0 t) (fun _ => M) (hg1.sub hg0) continuous_const hle
  simpa using this

/-- generic: an integral over the rival's belief whose integrand is a function of that belief. -/
lemma int_congr_bel {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (F : ℝ → ℝ) (g : ℝ → ℝ)
    (hF : ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qb = g (bel h qb)) :
    ∫ qb in (0:ℝ)..1, F qb = ∫ qb in (0:ℝ)..1, g (bel h qb) :=
  intervalIntegral.integral_congr (fun qb hqb => hF qb hqb)

section U
variable {c x : ℝ} (e : ProfileU)

/-- A's gross second-period revenue under uniform disclosure, own belief `q`, rival belief `w`. -/
noncomputable def gA (x q w : ℝ) : ℝ := ro x (1 + q - w) + rn (1 - x) (1 + w - q)
/-- B's gross second-period revenue under uniform disclosure, A-belief `u`, own belief `q`. -/
noncomputable def gB (x u q : ℝ) : ℝ := rn x (1 + u - q) + ro (1 - x) (1 + q - u)

lemma gA_cont (x q : ℝ) : Continuous (fun w => gA x q w) := by
  unfold gA
  exact (ro_cont.comp (show Continuous fun w : ℝ => (x, 1 + q - w) by fun_prop)).add
    (rn_cont.comp (show Continuous fun w : ℝ => (1 - x, 1 + w - q) by fun_prop))
lemma gB_cont (x q : ℝ) : Continuous (fun u => gB x u q) := by
  unfold gB
  exact (rn_cont.comp (show Continuous fun u : ℝ => (x, 1 + u - q) by fun_prop)).add
    (ro_cont.comp (show Continuous fun u : ℝ => (1 - x, 1 + q - u) by fun_prop))

lemma VA_eq (hx0 : 0 < x) (hx1 : x < 1) (he : IsStage2EqU c x e) {q : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qb in (0 : ℝ)..1, (revAturfA x q (bel e.qb qb) (e.σA q (bel e.qb qb)) +
        revAturfB x q (bel e.qb qb) (e.σB q (bel e.qb qb)))) =
      ∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb) := by
  obtain ⟨-, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  apply int_congr_bel hb0 hb1
  intro qb hqb
  have hw := bel_mem' hb0 hb1 hqb
  rw [σA_eq hx0 e.σA hNA hq hw, σB_eq hx1 e.σB hNB hq hw,
    revAA_val _ _ _ hx0 (by linarith [hq.1, hw.2]), revAB_val _ _ _ hx1 (by linarith [hq.2, hw.1])]
  rfl

lemma VB_eq (hx0 : 0 < x) (hx1 : x < 1) (he : IsStage2EqU c x e) {q : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qa in (0 : ℝ)..1, (revBturfA x (bel e.qa qa) q (e.σA (bel e.qa qa) q) +
        revBturfB x (bel e.qa qa) q (e.σB (bel e.qa qa) q))) =
      ∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q := by
  obtain ⟨⟨ha0, ha1⟩, -, hNA, hNB, -⟩ := he
  apply int_congr_bel ha0 ha1 (g := fun u => gB x u q)
  intro qa hqa
  have hu := bel_mem' ha0 ha1 hqa
  rw [σA_eq hx0 e.σA hNA hu hq, σB_eq hx1 e.σB hNB hu hq,
    revBA_val _ _ _ hx0 (by linarith [hu.1, hq.2]), revBB_val _ _ _ hx1 (by linarith [hq.1, hu.2])]
  rfl

lemma gA_lip (hx0 : 0 < x) (hx1 : x < 1) {q0 q w : ℝ} (hq0 : 0 ≤ q0) (hq : q0 ≤ q) (hq1 : q ≤ 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) : gA x q w - gA x q0 w ≤ 2 * (q - q0) := by
  unfold gA
  have h1 := ro_lip (L := x) (K0 := 1 + q0 - w) (K := 1 + q - w) hx0 (by linarith [hw.2]) (by linarith)
  have h2 := rn_lip (L := 1 - x) (K0 := 1 + w - q) (K := 1 + w - q0) (by linarith)
    (by linarith [hw.1]) (by linarith)
  nlinarith

lemma gB_lip (hx0 : 0 < x) (hx1 : x < 1) {q0 q u : ℝ} (hq0 : 0 ≤ q0) (hq : q0 ≤ q) (hq1 : q ≤ 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) : gB x u q - gB x u q0 ≤ 2 * (q - q0) := by
  unfold gB
  have h1 := ro_lip (L := 1 - x) (K0 := 1 + q0 - u) (K := 1 + q - u) (by linarith)
    (by linarith [hu.2]) (by linarith)
  have h2 := rn_lip (L := x) (K0 := 1 + u - q) (K := 1 + u - q0) hx0 (by linarith [hu.1]) (by linarith)
  nlinarith

/-- Any equilibrium threshold under uniform disclosure is at least `c`. -/
lemma thrU_lower (hc0 : 0 < c) (hc : c < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (he : IsStage2EqU c x e) : c ≤ e.qa ∧ c ≤ e.qb := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, hBRa, hBRb⟩ := he'
  constructor
  · rcases lt_or_ge e.qa 1 with hlt | hge
    · have := thr_lower (h := e.qa) (cost := c) (M := 2)
        (fun q => ∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb)) (by norm_num) hc0 ha0
        (fun q hq hlt => by
          have := (hBRa q hq).1 hlt
          beta_reduce at this
          rwa [VA_eq e hx0 hx1 he hq, VA_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          exact int_bel_sub_le hb0 hb1 _ _ (gA_cont x q) (gA_cont x (e.qa / 2)) _
            (fun t ht => gA_lip hx0 hx1 (by linarith) (by linarith) hq.2 ht)) hlt
      linarith
    · linarith
  · rcases lt_or_ge e.qb 1 with hlt | hge
    · have := thr_lower (h := e.qb) (cost := c) (M := 2)
        (fun q => ∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q) (by norm_num) hc0 hb0
        (fun q hq hlt => by
          have := (hBRb q hq).1 hlt
          beta_reduce at this
          rwa [VB_eq e hx0 hx1 he hq, VB_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          exact int_bel_sub_le ha0 ha1 (fun u => gB x u q) (fun u => gB x u (e.qb / 2))
            (gB_cont x q) (gB_cont x (e.qb / 2)) _
            (fun t ht => gB_lip hx0 hx1 (by linarith) (by linarith) hq.2 ht)) hlt
      linarith
    · linarith

/-- In region 1 the uniform thresholds are the roots of the quadratic indifference equations. -/
lemma thrU_region1 (hc0 : 0 < c) (hc : c < 5 / 36) (hx0 : 0 < x) (hx1 : x < 1)
    (he : IsStage2EqU c x e) (hreg : SupportRegion1U x e) :
    3 * e.qa ^ 2 + (6 - 4 * x) * e.qa = 36 * c ∧ 3 * e.qb ^ 2 + (2 + 4 * x) * e.qb = 36 * c := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, hBRa, hBRb⟩ := he'
  obtain ⟨hr1, hr2⟩ := hreg
  obtain ⟨hla, hlb⟩ := thrU_lower e hc0 (by linarith) hx0 hx1 he
  constructor
  · have hV : ∀ q ∈ Set.Icc (e.qa / 2) 1, (∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb)) =
        1 / 9 * q ^ 2 + (3 - 2 * x) / 9 * q +
        (((1 + 2 * x) ^ 2 + (3 - 4 * x) ^ 2 - (4 - 2 * x) + 2 * (1 / 3 - e.qb ^ 3 / 12)) / 18) := by
      intro q hq
      rw [int_congr_bel hb0 hb1 _ (fun w => ((1 + 2 * x + q) ^ 2 + (3 - 4 * x + q) ^ 2) / 18
        + (-(2 * (4 - 2 * x + 2 * q)) / 18) * w + (2 / 18) * w ^ 2)]
      · rw [int_bel_quad hb0 hb1]; ring
      · intro qb hqb
        have hw := bel_mem' hb0 hb1 hqb
        have hw2 := bel_ge_half hb0 hqb
        unfold gA
        rw [ro_int (by linarith [hw.2, hq.1]) (by linarith [hq.2]),
          rn_int (by linarith [hw.2, hq.1])]
        ring
    have := thr_quad (h := e.qa) (cost := c) (A := 1 / 9) (B := (3 - 2 * x) / 9)
      (fun q => ∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb)) (by norm_num) (by linarith)
      (by linarith) ha1 hV
      (fun q hq => by
        have h := hBRa q hq
        beta_reduce at h
        rwa [VA_eq e hx0 hx1 he hq, VA_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at h)
      (by linarith)
    linarith
  · have hV : ∀ q ∈ Set.Icc (e.qb / 2) 1, (∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q) =
        1 / 9 * q ^ 2 + (1 + 2 * x) / 9 * q +
        (((4 * x - 1) ^ 2 + (3 - 2 * x) ^ 2 - (2 + 2 * x) + 2 * (1 / 3 - e.qa ^ 3 / 12)) / 18) := by
      intro q hq
      rw [int_congr_bel ha0 ha1 _ (fun u => ((4 * x - 1 + q) ^ 2 + (3 - 2 * x + q) ^ 2) / 18
        + (-(2 * (2 + 2 * x + 2 * q)) / 18) * u + (2 / 18) * u ^ 2)]
      · rw [int_bel_quad ha0 ha1]; ring
      · intro qa hqa
        have hu := bel_mem' ha0 ha1 hqa
        have hu2 := bel_ge_half ha0 hqa
        unfold gB
        rw [rn_int (by linarith [hu.2, hq.1]),
          ro_int (by linarith [hu.2, hq.1]) (by linarith [hq.2])]
        ring
    have := thr_quad (h := e.qb) (cost := c) (A := 1 / 9) (B := (1 + 2 * x) / 9)
      (fun q => ∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q) (by norm_num) (by linarith)
      (by linarith) hb1 hV
      (fun q hq => by
        have h := hBRb q hq
        beta_reduce at h
        rwa [VB_eq e hx0 hx1 he hq, VB_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at h)
      (by linarith)
    linarith

end U

end BBDLib

-- ===== Corn =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

/-! ## Corner estimates for the uniform-disclosure existence proof -/

lemma ite_int {h c : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    IntervalIntegrable (fun q : ℝ => if h < q then c else 0) volume 0 1 ∧
    ∫ q in (0:ℝ)..1, (if h < q then c else 0) = c * (1 - h) := by
  have hiA : IntervalIntegrable (fun q : ℝ => if h < q then c else 0) volume 0 h := by
    have : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 h := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h0] at hq
    simp [not_lt.2 hq.2]
  have hiB : IntervalIntegrable (fun q : ℝ => if h < q then c else 0) volume h 1 := by
    have : IntervalIntegrable (fun _ : ℝ => c) volume h 1 := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h1] at hq
    simp [hq.1]
  refine ⟨hiA.trans hiB, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hiA hiB]
  have e1 : ∫ q in (0 : ℝ)..h, (if h < q then c else 0) = ∫ q in (0 : ℝ)..h, (0:ℝ) :=
    intervalIntegral.integral_congr (fun q hq => by
      rw [Set.uIcc_of_le h0] at hq; simp [not_lt.2 hq.2])
  have e2 : ∫ q in h..1, (if h < q then c else 0) = ∫ q in h..1, c :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun q hq => by
      rw [Set.uIoc_of_le h1] at hq; simp [hq.1]))
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp; ring

lemma int2_quad {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (a b d e f g : ℝ) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb + e * bel ha qa ^ 2
      + f * bel hb qb ^ 2 + g * bel ha qa * bel hb qb) =
      a + b / 2 + d / 2 + e * (1 / 3 - ha ^ 3 / 12) + f * (1 / 3 - hb ^ 3 / 12) + g / 4 := by
  have hin : ∀ qa, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb + e * bel ha qa ^ 2
      + f * bel hb qb ^ 2 + g * bel ha qa * bel hb qb) =
      (a + d / 2 + f * (1 / 3 - hb ^ 3 / 12)) + (b + g / 2) * bel ha qa + e * bel ha qa ^ 2 := by
    intro qa
    have := int_bel_quad hb0 hb1 (a + b * bel ha qa + e * bel ha qa ^ 2) (d + g * bel ha qa) f
    calc _ = ∫ qb in (0:ℝ)..1, ((a + b * bel ha qa + e * bel ha qa ^ 2) +
          (d + g * bel ha qa) * bel hb qb + f * bel hb qb ^ 2) := by
          congr 1; funext qb; ring
      _ = _ := by rw [this]; ring
  simp_rw [hin]
  rw [int_bel_quad ha0 ha1]; ring

lemma gA_ucont (x : ℝ) : Continuous (Function.uncurry (gA x)) := by
  have : Continuous (fun p : ℝ × ℝ => gA x p.1 p.2) := by
    unfold gA
    exact (ro_cont.comp (show Continuous fun p : ℝ × ℝ => (x, 1 + p.1 - p.2) by fun_prop)).add
      (rn_cont.comp (show Continuous fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1) by fun_prop))
  exact this

lemma gB_ucont (x : ℝ) : Continuous (Function.uncurry (gB x)) := by
  have : Continuous (fun p : ℝ × ℝ => gB x p.1 p.2) := by
    unfold gB
    exact (rn_cont.comp (show Continuous fun p : ℝ × ℝ => (x, 1 + p.1 - p.2) by fun_prop)).add
      (ro_cont.comp (show Continuous fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1) by fun_prop))
  exact this

lemma gB_cont2 (x u : ℝ) : Continuous (fun q => gB x u q) := by
  unfold gB
  exact (rn_cont.comp (show Continuous fun q : ℝ => (x, 1 + u - q) by fun_prop)).add
    (ro_cont.comp (show Continuous fun q : ℝ => (1 - x, 1 + q - u) by fun_prop))

lemma gA_cont1 (x w : ℝ) : Continuous (fun q => gA x q w) := by
  unfold gA
  exact (ro_cont.comp (show Continuous fun q : ℝ => (x, 1 + q - w) by fun_prop)).add
    (rn_cont.comp (show Continuous fun q : ℝ => (1 - x, 1 + w - q) by fun_prop))

lemma ro_zero {K : ℝ} (hK : 0 ≤ K) : ro 0 K = 0 := by
  rw [ro_corner (by linarith)]; ring

lemma rn_zero {K : ℝ} (hK : 0 ≤ K) : rn 0 K = 0 := rn_corner (by linarith)

lemma revA_sum {c x : ℝ} {e : ProfileU} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : IsStage2EqU c x e)
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    revAturfA x u w (e.σA u w) + revAturfB x u w (e.σB u w) = gA x u w := by
  obtain ⟨-, -, hNA, hNB, -⟩ := he
  unfold gA
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · subst h0
    have e1 : revAturfA 0 u w (e.σA u w) = 0 := by
      unfold revAturfA xaTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σB_eq (by norm_num) e.σB hNB hu hw, revAB_val _ _ _ (by norm_num)
      (by linarith [hu.2, hw.1]), ro_zero (by linarith [hu.1, hw.2])]
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · subst h1
    have e1 : revAturfB 1 u w (e.σB u w) = 0 := by
      unfold revAturfB xbTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σA_eq (by norm_num) e.σA hNA hu hw, revAA_val _ _ _ (by norm_num)
      (by linarith [hu.1, hw.2]), sub_self, rn_zero (by linarith [hu.2, hw.1])]
  rw [σA_eq h0 e.σA hNA hu hw, σB_eq h1 e.σB hNB hu hw,
    revAA_val _ _ _ h0 (by linarith [hu.1, hw.2]), revAB_val _ _ _ h1 (by linarith [hu.2, hw.1])]

lemma revB_sum {c x : ℝ} {e : ProfileU} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : IsStage2EqU c x e)
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    revBturfA x u w (e.σA u w) + revBturfB x u w (e.σB u w) = gB x u w := by
  obtain ⟨-, -, hNA, hNB, -⟩ := he
  unfold gB
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · subst h0
    have e1 : revBturfA 0 u w (e.σA u w) = 0 := by
      unfold revBturfA xaTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σB_eq (by norm_num) e.σB hNB hu hw, revBB_val _ _ _ (by norm_num)
      (by linarith [hu.2, hw.1]), rn_zero (by linarith [hu.1, hw.2])]
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · subst h1
    have e1 : revBturfB 1 u w (e.σB u w) = 0 := by
      unfold revBturfB xbTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σA_eq (by norm_num) e.σA hNA hu hw, revBA_val _ _ _ (by norm_num)
      (by linarith [hu.1, hw.2]), sub_self, ro_zero (by linarith [hu.2, hw.1])]
  rw [σA_eq h0 e.σA hNA hu hw, σB_eq h1 e.σB hNB hu hw,
    revBA_val _ _ _ h0 (by linarith [hu.1, hw.2]), revBB_val _ _ _ h1 (by linarith [hu.2, hw.1])]

lemma exA_eq {c x : ℝ} {e : ProfileU} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : IsStage2EqU c x e) :
    exAnteA_U c x e =
      (∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, gA x (bel e.qa qa) (bel e.qb qb)) - c * (1 - e.qa) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  unfold exAnteA_U
  have hin : ∀ qa ∈ Set.uIcc (0:ℝ) 1, (∫ qb in (0:ℝ)..1,
      (revAturfA x (bel e.qa qa) (bel e.qb qb) (e.σA (bel e.qa qa) (bel e.qb qb))
      + revAturfB x (bel e.qa qa) (bel e.qb qb) (e.σB (bel e.qa qa) (bel e.qb qb))
      - (if e.qa < qa then c else 0))) =
      (∫ qb in (0:ℝ)..1, gA x (bel e.qa qa) (bel e.qb qb)) - (if e.qa < qa then c else 0) := by
    intro qa hqa
    have hu := bel_mem' ha0 ha1 hqa
    rw [intervalIntegral.integral_congr (g := fun qb => gA x (bel e.qa qa) (bel e.qb qb) -
      (if e.qa < qa then c else 0)) (fun qb hqb => by
        simp only
        rw [revA_sum hx0 hx1 he hu (bel_mem' hb0 hb1 hqb)])]
    rw [intervalIntegral.integral_sub (intervalIntegrable_bel_comp hb0 hb1 _ (gA_cont x _))
      intervalIntegrable_const]
    simp
  rw [intervalIntegral.integral_congr hin]
  have hfun : (fun qa => ∫ qb in (0:ℝ)..1, gA x (bel e.qa qa) (bel e.qb qb)) =
      fun qa => innerE e.qb (gA x) (bel e.qa qa) :=
    funext fun qa => int_bel_comp hb0 hb1 (gA x (bel e.qa qa)) (gA_cont _ _)
  have hI : IntervalIntegrable (fun qa => ∫ qb in (0:ℝ)..1, gA x (bel e.qa qa) (bel e.qb qb))
      volume 0 1 := by
    rw [hfun]; exact intervalIntegrable_bel_comp ha0 ha1 _ (innerE_cont _ _ (gA_ucont x))
  obtain ⟨hite, hiteI⟩ := ite_int (c := c) ha0 ha1
  rw [intervalIntegral.integral_sub hI hite, hiteI]

lemma exB_eq {c x : ℝ} {e : ProfileU} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : IsStage2EqU c x e) :
    exAnteB_U c x e =
      (∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, gB x (bel e.qa qa) (bel e.qb qb)) - c * (1 - e.qb) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  unfold exAnteB_U
  obtain ⟨hite, hiteI⟩ := ite_int (c := c) hb0 hb1
  have hin : ∀ qa ∈ Set.uIcc (0:ℝ) 1, (∫ qb in (0:ℝ)..1,
      (revBturfA x (bel e.qa qa) (bel e.qb qb) (e.σA (bel e.qa qa) (bel e.qb qb))
      + revBturfB x (bel e.qa qa) (bel e.qb qb) (e.σB (bel e.qa qa) (bel e.qb qb))
      - (if e.qb < qb then c else 0))) =
      (∫ qb in (0:ℝ)..1, gB x (bel e.qa qa) (bel e.qb qb)) - c * (1 - e.qb) := by
    intro qa hqa
    have hu := bel_mem' ha0 ha1 hqa
    rw [intervalIntegral.integral_congr (g := fun qb => gB x (bel e.qa qa) (bel e.qb qb) -
      (if e.qb < qb then c else 0)) (fun qb hqb => by
        simp only
        rw [revB_sum hx0 hx1 he hu (bel_mem' hb0 hb1 hqb)])]
    rw [intervalIntegral.integral_sub (intervalIntegrable_bel_comp hb0 hb1 _ (gB_cont2 x _))
      hite, hiteI]
  rw [intervalIntegral.integral_congr hin]
  have hfun : (fun qa => ∫ qb in (0:ℝ)..1, gB x (bel e.qa qa) (bel e.qb qb)) =
      fun qa => innerE e.qb (gB x) (bel e.qa qa) :=
    funext fun qa => int_bel_comp hb0 hb1 (gB x (bel e.qa qa)) (gB_cont2 _ _)
  have hI : IntervalIntegrable (fun qa => ∫ qb in (0:ℝ)..1, gB x (bel e.qa qa) (bel e.qb qb))
      volume 0 1 := by
    rw [hfun]; exact intervalIntegrable_bel_comp ha0 ha1 _ (innerE_cont _ _ (gB_ucont x))
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const]
  simp

/-! closed forms of the gross revenues at the three relevant shares. -/

lemma gA_zero {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    gA 0 u w = (3 + u - w) ^ 2 / 18 := by
  unfold gA
  rw [ro_zero (by linarith [hu.1, hw.2]), rn_int (by linarith [hu.1, hw.2])]; ring

lemma gA_one {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    gA 1 u w = (3 + u - w) ^ 2 / 18 := by
  unfold gA
  rw [ro_int (by linarith [hu.1, hw.2]) (by linarith [hu.2, hw.1]), sub_self,
    rn_zero (by linarith [hu.2, hw.1])]; ring

lemma gA_half {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    gA (1 / 2) u w = (2 + u - w) ^ 2 / 18 + (1 + u - w) ^ 2 / 18 := by
  unfold gA
  rw [ro_int (by linarith [hu.1, hw.2]) (by linarith [hu.2, hw.1]),
    rn_int (by linarith [hu.1, hw.2])]; ring

lemma gB_zero {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    gB 0 u w = (3 + w - u) ^ 2 / 18 := by
  unfold gB
  rw [rn_zero (by linarith [hu.1, hw.2]), ro_int (by linarith [hu.2, hw.1])
    (by linarith [hu.1, hw.2])]; ring

lemma gB_one {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    gB 1 u w = (3 + w - u) ^ 2 / 18 := by
  unfold gB
  rw [rn_int (by linarith [hu.2, hw.1]), sub_self, ro_zero (by linarith [hu.2, hw.1])]; ring

lemma gB_half {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    gB (1 / 2) u w = (1 + w - u) ^ 2 / 18 + (2 + w - u) ^ 2 / 18 := by
  unfold gB
  rw [rn_int (by linarith [hu.2, hw.1]), ro_int (by linarith [hu.2, hw.1])
    (by linarith [hu.1, hw.2])]; ring

/-- generic evaluation: double belief-integral of a function equal on `[0,1]²` to a quadratic. -/
lemma int2_congr_quad {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (G : ℝ → ℝ → ℝ) (a b d e f g : ℝ)
    (hG : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
      G u w = a + b * u + d * w + e * u ^ 2 + f * w ^ 2 + g * u * w) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, G (bel ha qa) (bel hb qb) =
      a + b / 2 + d / 2 + e * (1 / 3 - ha ^ 3 / 12) + f * (1 / 3 - hb ^ 3 / 12) + g / 4 := by
  rw [← int2_quad ha0 ha1 hb0 hb1]
  apply intervalIntegral.integral_congr; intro qa hqa
  apply intervalIntegral.integral_congr; intro qb hqb
  exact hG _ (bel_mem' ha0 ha1 hqa) _ (bel_mem' hb0 hb1 hqb)

lemma exA_zero {c : ℝ} {e : ProfileU} (he : IsStage2EqU c 0 e) :
    exAnteA_U c 0 e = (9 + (1 / 3 - e.qa ^ 3 / 12) + (1 / 3 - e.qb ^ 3 / 12) - 1 / 2) / 18
      - c * (1 - e.qa) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  rw [exA_eq le_rfl zero_le_one he, int2_congr_quad ha0 ha1 hb0 hb1 (gA 0)
    (9 / 18) (6 / 18) (-6 / 18) (1 / 18) (1 / 18) (-2 / 18)
    (fun u hu w hw => by rw [gA_zero hu hw]; ring)]
  ring

lemma exA_one {c : ℝ} {e : ProfileU} (he : IsStage2EqU c 1 e) :
    exAnteA_U c 1 e = (9 + (1 / 3 - e.qa ^ 3 / 12) + (1 / 3 - e.qb ^ 3 / 12) - 1 / 2) / 18
      - c * (1 - e.qa) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  rw [exA_eq zero_le_one le_rfl he, int2_congr_quad ha0 ha1 hb0 hb1 (gA 1)
    (9 / 18) (6 / 18) (-6 / 18) (1 / 18) (1 / 18) (-2 / 18)
    (fun u hu w hw => by rw [gA_one hu hw]; ring)]
  ring

lemma exA_half {c : ℝ} {e : ProfileU} (he : IsStage2EqU c (1 / 2) e) :
    exAnteA_U c (1 / 2) e =
      (5 + 2 * ((1 / 3 - e.qa ^ 3 / 12) + (1 / 3 - e.qb ^ 3 / 12) - 1 / 2)) / 18
      - c * (1 - e.qa) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  rw [exA_eq (by norm_num) (by norm_num) he, int2_congr_quad ha0 ha1 hb0 hb1 (gA (1 / 2))
    (5 / 18) (6 / 18) (-6 / 18) (2 / 18) (2 / 18) (-4 / 18)
    (fun u hu w hw => by rw [gA_half hu hw]; ring)]
  ring

lemma exB_zero {c : ℝ} {e : ProfileU} (he : IsStage2EqU c 0 e) :
    exAnteB_U c 0 e = (9 + (1 / 3 - e.qa ^ 3 / 12) + (1 / 3 - e.qb ^ 3 / 12) - 1 / 2) / 18
      - c * (1 - e.qb) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  rw [exB_eq le_rfl zero_le_one he, int2_congr_quad ha0 ha1 hb0 hb1 (gB 0)
    (9 / 18) (-6 / 18) (6 / 18) (1 / 18) (1 / 18) (-2 / 18)
    (fun u hu w hw => by rw [gB_zero hu hw]; ring)]
  ring

lemma exB_one {c : ℝ} {e : ProfileU} (he : IsStage2EqU c 1 e) :
    exAnteB_U c 1 e = (9 + (1 / 3 - e.qa ^ 3 / 12) + (1 / 3 - e.qb ^ 3 / 12) - 1 / 2) / 18
      - c * (1 - e.qb) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  rw [exB_eq zero_le_one le_rfl he, int2_congr_quad ha0 ha1 hb0 hb1 (gB 1)
    (9 / 18) (-6 / 18) (6 / 18) (1 / 18) (1 / 18) (-2 / 18)
    (fun u hu w hw => by rw [gB_one hu hw]; ring)]
  ring

lemma exB_half {c : ℝ} {e : ProfileU} (he : IsStage2EqU c (1 / 2) e) :
    exAnteB_U c (1 / 2) e =
      (5 + 2 * ((1 / 3 - e.qa ^ 3 / 12) + (1 / 3 - e.qb ^ 3 / 12) - 1 / 2)) / 18
      - c * (1 - e.qb) := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -⟩ := he'
  rw [exB_eq (by norm_num) (by norm_num) he, int2_congr_quad ha0 ha1 hb0 hb1 (gB (1 / 2))
    (5 / 18) (-6 / 18) (6 / 18) (2 / 18) (2 / 18) (-4 / 18)
    (fun u hu w hw => by rw [gB_half hu hw]; ring)]
  ring

end BBDLib

-- ===== Gam =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma ro_eq (L K : ℝ) : ro L K = (K + 2 * L) ^ 2 / 18 + max (K - 4 * L) 0 * (10 * L - K) / 18 := by
  unfold ro po
  rcases le_total K (4 * L) with h | h
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma rn_eq (L K : ℝ) : rn L K = (max (4 * L - K) 0) ^ 2 / 18 := by
  unfold rn pn
  rcases le_total K (4 * L) with h | h
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- three-point convexity of `ro L`. -/
lemma ro_conv3 {L t1 t2 t3 : ℝ} (hL : 0 ≤ L) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) :
    (ro L t2 - ro L t1) * (t3 - t2) ≤ (ro L t3 - ro L t2) * (t2 - t1) := by
  rw [ro_eq, ro_eq, ro_eq]
  have d1 := sub_nonneg.2 h12
  have d2 := sub_nonneg.2 h23
  rcases le_total t2 (4 * L) with a2 | a2
  · have a1 : t1 ≤ 4 * L := by linarith
    rw [max_eq_right (by linarith : t1 - 4 * L ≤ 0), max_eq_right (by linarith : t2 - 4 * L ≤ 0)]
    rcases le_total t3 (4 * L) with a3 | a3
    · rw [max_eq_right (by linarith : t3 - 4 * L ≤ 0)]
      nlinarith [mul_nonneg (mul_nonneg d1 d2) (add_nonneg d1 d2)]
    · rw [max_eq_left (by linarith : 0 ≤ t3 - 4 * L)]
      have b1 := sub_nonneg.2 a1
      have b2 := sub_nonneg.2 a2
      have b3 := sub_nonneg.2 a3
      nlinarith [mul_nonneg (mul_nonneg d1 b1) b2, mul_nonneg (mul_nonneg d1 b3) hL,
        mul_nonneg (mul_nonneg d1 b3) b1, mul_nonneg (mul_nonneg d1 b3) b2]
  · have a3 : 4 * L ≤ t3 := by linarith
    rw [max_eq_left (by linarith : 0 ≤ t2 - 4 * L), max_eq_left (by linarith : 0 ≤ t3 - 4 * L)]
    rcases le_total t1 (4 * L) with a1 | a1
    · rw [max_eq_right (by linarith : t1 - 4 * L ≤ 0)]
      have b1 := sub_nonneg.2 a1
      have b2 := sub_nonneg.2 a2
      have : 0 ≤ 10 * L - t1 := by linarith
      nlinarith [mul_nonneg (mul_nonneg d2 b1) this, mul_nonneg (mul_nonneg d2 b1) b2,
        mul_nonneg (mul_nonneg d2 b2) hL, mul_nonneg (mul_nonneg d1 d2) hL]
    · rw [max_eq_left (by linarith : 0 ≤ t1 - 4 * L)]
      nlinarith

lemma rn_conv3 {L t1 t2 t3 : ℝ} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) :
    (rn L t2 - rn L t1) * (t3 - t2) ≤ (rn L t3 - rn L t2) * (t2 - t1) := by
  rw [rn_eq, rn_eq, rn_eq]
  have d1 := sub_nonneg.2 h12
  have d2 := sub_nonneg.2 h23
  rcases le_total t2 (4 * L) with a2 | a2
  · have a1 : t1 ≤ 4 * L := by linarith
    rw [max_eq_left (by linarith : 0 ≤ 4 * L - t1), max_eq_left (by linarith : 0 ≤ 4 * L - t2)]
    rcases le_total t3 (4 * L) with a3 | a3
    · rw [max_eq_left (by linarith : 0 ≤ 4 * L - t3)]
      nlinarith [mul_nonneg (mul_nonneg d1 d2) (add_nonneg d1 d2)]
    · rw [max_eq_right (by linarith : 4 * L - t3 ≤ 0)]
      have b1 := sub_nonneg.2 a1
      have b2 := sub_nonneg.2 a2
      have b3 := sub_nonneg.2 a3
      nlinarith [mul_nonneg (mul_nonneg d1 b1) b2, mul_nonneg (mul_nonneg d1 b1) b3,
        mul_nonneg (mul_nonneg d1 b2) b3]
  · rw [max_eq_right (by linarith : 4 * L - t2 ≤ 0), max_eq_right (by linarith : 4 * L - t3 ≤ 0)]
    have : (max (4 * L - t1) 0) ^ 2 / 18 ≥ 0 := by positivity
    nlinarith [mul_nonneg this d2]

/-- A's second-period revenue as a function of the belief difference `y = u - w`. -/
noncomputable def gam (x y : ℝ) : ℝ := ro x (1 + y) + rn (1 - x) (1 - y)

lemma gA_eq_gam (x q w : ℝ) : gA x q w = gam x (q - w) := by
  simp only [gA, gam]; congr 1 <;> congr 1 <;> ring

lemma gB_eq_gam (x u q : ℝ) : gB x u q = gam (1 - x) (q - u) := by
  simp only [gB, gam]; rw [add_comm]; congr 1 <;> congr 1 <;> ring

lemma gam_cont : Continuous (fun p : ℝ × ℝ => gam p.1 p.2) := by
  unfold gam
  exact (ro_cont.comp (show Continuous fun p : ℝ × ℝ => (p.1, 1 + p.2) by fun_prop)).add
    (rn_cont.comp (show Continuous fun p : ℝ × ℝ => (1 - p.1, 1 - p.2) by fun_prop))

lemma gam_cont1 (x : ℝ) : Continuous (gam x) :=
  gam_cont.comp (continuous_const.prodMk continuous_id)

lemma gam_conv3 {x y1 y2 y3 : ℝ} (hx : 0 ≤ x) (h12 : y1 ≤ y2) (h23 : y2 ≤ y3) :
    (gam x y2 - gam x y1) * (y3 - y2) ≤ (gam x y3 - gam x y2) * (y2 - y1) := by
  have h1 := ro_conv3 (L := x) (t1 := 1 + y1) (t2 := 1 + y2) (t3 := 1 + y3) hx (by linarith)
    (by linarith)
  have h2 := rn_conv3 (L := 1 - x) (t1 := 1 - y3) (t2 := 1 - y2) (t3 := 1 - y1) (by linarith)
    (by linarith)
  unfold gam
  nlinarith [h1, h2]

lemma gam_convex {x : ℝ} (hx : 0 ≤ x) : ConvexOn ℝ Set.univ (gam x) := by
  rw [convexOn_iff_slope_mono_adjacent]
  refine ⟨convex_univ, fun a b c _ _ hab hbc => ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have := gam_conv3 hx hab.le hbc.le
  linarith

/-- secant slopes of a convex function increase when both endpoints move right. -/
lemma chord_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {b1 b2 a1 a2 : ℝ} (hb : b1 < b2)
    (ha : a1 < a2) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    (f b2 - f b1) / (b2 - b1) ≤ (f a2 - f a1) / (a2 - a1) := by
  have s1 := hf.secant_mono (a := b1) (x := b2) (y := a2) trivial trivial trivial (ne_of_gt hb)
    (by intro h; linarith) h2
  have s2 := hf.secant_mono (a := a2) (x := b1) (y := a1) trivial trivial trivial
    (by intro h; linarith) (ne_of_lt ha) h1
  have e1 : (f b1 - f a2) / (b1 - a2) = (f a2 - f b1) / (a2 - b1) := by
    rw [← neg_div_neg_eq]; ring_nf
  have e2 : (f a1 - f a2) / (a1 - a2) = (f a2 - f a1) / (a2 - a1) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [e1, e2] at s2
  linarith

lemma ro_mono {L K1 K2 : ℝ} (hL : 0 ≤ L) (hK : -2 * L ≤ K1) (h : K1 ≤ K2) : ro L K1 ≤ ro L K2 := by
  rw [ro_eq, ro_eq]
  rcases le_total K1 (4 * L) with a1 | a1 <;> rcases le_total K2 (4 * L) with a2 | a2
  · rw [max_eq_right (by linarith : K1 - 4 * L ≤ 0), max_eq_right (by linarith : K2 - 4 * L ≤ 0)]
    nlinarith
  · rw [max_eq_right (by linarith : K1 - 4 * L ≤ 0), max_eq_left (by linarith : 0 ≤ K2 - 4 * L)]
    nlinarith
  · have : K1 = K2 := by linarith
    rw [this]
  · rw [max_eq_left (by linarith : 0 ≤ K1 - 4 * L), max_eq_left (by linarith : 0 ≤ K2 - 4 * L)]
    nlinarith

lemma rn_anti {L K1 K2 : ℝ} (h : K1 ≤ K2) : rn L K2 ≤ rn L K1 := by
  rw [rn_eq, rn_eq]
  have h0 : 0 ≤ max (4 * L - K2) 0 := le_max_right _ _
  have h1 : max (4 * L - K2) 0 ≤ max (4 * L - K1) 0 := max_le_max (by linarith) le_rfl
  have := pow_le_pow_left₀ h0 h1 2
  linarith

lemma gam_mono {x y1 y2 : ℝ} (hx0 : 0 ≤ x) (hy1 : -1 ≤ y1) (h : y1 ≤ y2) :
    gam x y1 ≤ gam x y2 := by
  unfold gam
  have := ro_mono (L := x) (K1 := 1 + y1) (K2 := 1 + y2) hx0 (by linarith) (by linarith)
  have := rn_anti (L := 1 - x) (K1 := 1 - y2) (K2 := 1 - y1) (by linarith)
  linarith

end BBDLib

-- ===== GamG =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

/-- the quadratic (interior) part of `gam`. -/
noncomputable def Qd (x y : ℝ) : ℝ := ((1 + 2 * x + y) ^ 2 + (3 - 4 * x + y) ^ 2) / 18
/-- owner-turf corner correction. -/
noncomputable def co (x y : ℝ) : ℝ := max (1 + y - 4 * x) 0 * (10 * x - 1 - y) / 18
/-- poaching-turf corner correction. -/
noncomputable def cn (x y : ℝ) : ℝ := (max (4 * x - 3 - y) 0) ^ 2 / 18

lemma sq_max_eq (t : ℝ) : (max t 0) ^ 2 = t ^ 2 - (max (-t) 0) ^ 2 := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma gam_decomp (x y : ℝ) : gam x y = Qd x y + co x y - cn x y := by
  unfold gam Qd co cn
  rw [ro_eq, rn_eq, show 4 * (1 - x) - (1 - y) = 3 - 4 * x + y by ring, sq_max_eq,
    show -(3 - 4 * x + y) = 4 * x - 3 - y by ring]
  ring

lemma cn_zero {x y : ℝ} (hx : x ≤ 1 / 2) (hy : -1 ≤ y) : cn x y = 0 := by
  unfold cn; rw [max_eq_right (by linarith)]; ring

lemma co_zero {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : y ≤ 1) : co x y = 0 := by
  unfold co; rw [max_eq_right (by linarith)]; ring

/-! ## chord lower bounds for `gam x` in four regimes -/

lemma chord_i {x y1 y2 : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hy1 : -1 ≤ y1) (h : y1 ≤ y2) :
    (y2 - y1) * ((3 - 4 * x) / 9 + 1 / 9 * y1) ≤ gam x y2 - gam x y1 := by
  have hm := ro_mono (L := x) (K1 := 1 + y1) (K2 := 1 + y2) hx0 (by linarith) (by linarith)
  unfold gam
  rw [rn_eq, rn_eq, max_eq_left (by linarith), max_eq_left (by linarith)]
  nlinarith

lemma co_mono {x y1 y2 : ℝ} (hx0 : 2 / 7 ≤ x) (hy1 : -1 ≤ y1) (h : y1 ≤ y2) (hy2 : y2 ≤ 1) :
    co x y1 ≤ co x y2 := by
  unfold co
  rcases le_total (1 + y1 - 4 * x) 0 with a1 | a1 <;>
    rcases le_total (1 + y2 - 4 * x) 0 with a2 | a2
  · rw [max_eq_right a1, max_eq_right a2]; simp
  · rw [max_eq_right a1, max_eq_left a2]; nlinarith
  · have : y1 = y2 := by linarith
    rw [this]
  · rw [max_eq_left a1, max_eq_left a2]; nlinarith

lemma chord_ii {x y1 y2 : ℝ} (hx0 : 2 / 7 ≤ x) (hx : x ≤ 1 / 2) (hy1 : -1 ≤ y1) (h : y1 ≤ y2)
    (hy2 : y2 ≤ 1) :
    (y2 - y1) * ((4 - 2 * x) / 9 + 2 / 9 * y1) ≤ gam x y2 - gam x y1 := by
  rw [gam_decomp, gam_decomp, cn_zero hx hy1, cn_zero hx (by linarith)]
  have := co_mono hx0 hy1 h hy2
  unfold Qd; nlinarith

lemma cn_anti {x y1 y2 : ℝ} (h : y1 ≤ y2) : cn x y2 ≤ cn x y1 := by
  unfold cn
  have h0 : 0 ≤ max (4 * x - 3 - y2) 0 := le_max_right _ _
  have h1 : max (4 * x - 3 - y2) 0 ≤ max (4 * x - 3 - y1) 0 := max_le_max (by linarith) le_rfl
  have := pow_le_pow_left₀ h0 h1 2
  linarith

lemma chord_iii {x y1 y2 : ℝ} (hx : 1 / 2 ≤ x) (h : y1 ≤ y2) (hy2 : y2 ≤ 1) :
    (y2 - y1) * ((4 - 2 * x) / 9 + 2 / 9 * y1) ≤ gam x y2 - gam x y1 := by
  rw [gam_decomp, gam_decomp, co_zero hx hy2, co_zero hx (by linarith)]
  have := cn_anti (x := x) h
  unfold Qd; nlinarith

lemma chord_iv {x y1 y2 : ℝ} (hx : 1 / 2 ≤ x) (h : y1 ≤ y2) (hy2 : y2 ≤ 1) :
    (y2 - y1) * ((1 + 2 * x) / 9 + 1 / 9 * y1) ≤ gam x y2 - gam x y1 := by
  rw [gam_decomp, gam_decomp, co_zero hx hy2, co_zero hx (by linarith)]
  unfold Qd cn
  rcases le_total (4 * x - 3 - y1) 0 with a1 | a1 <;>
    rcases le_total (4 * x - 3 - y2) 0 with a2 | a2
  · rw [max_eq_right a1, max_eq_right a2]; nlinarith
  · have : y1 = y2 := by linarith
    rw [this]; simp
  · rw [max_eq_left a1, max_eq_right a2]; nlinarith
  · rw [max_eq_left a1, max_eq_left a2]; nlinarith

/-! ## the expected revenue and the disclosure gain -/

/-- expected revenue of a firm with own belief `s` against a rival with threshold `h`. -/
noncomputable def Rf (x h s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, gam x (s - bel h t)
/-- the disclosure gain at threshold `q`. -/
noncomputable def Gf (x h q : ℝ) : ℝ := Rf x h q - Rf x h (q / 2)

lemma gam_shift_cont (x s : ℝ) : Continuous (fun w => gam x (s - w)) :=
  (gam_cont1 x).comp (by fun_prop)

lemma Gf_eq_int {x h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Gf x h q = ∫ t in (0:ℝ)..1, (gam x (q - bel h t) - gam x (q / 2 - bel h t)) := by
  unfold Gf Rf
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_bel_comp h0 h1 _ (gam_shift_cont x q))
    (intervalIntegrable_bel_comp h0 h1 _ (gam_shift_cont x (q / 2)))]

lemma Gf_slope {x h a b q1 q2 : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hb : 0 ≤ b)
    (hch : ∀ y1 y2 : ℝ, -1 ≤ y1 → y1 ≤ y2 → y2 ≤ 1 → (y2 - y1) * (a + b * y1) ≤ gam x y2 - gam x y1)
    (hq1 : 0 ≤ q1) (h12 : q1 ≤ q2) (hq2 : q2 ≤ 1) :
    (q2 - q1) * (a - b / 2) / 2 ≤ Gf x h q2 - Gf x h q1 := by
  rw [Gf_eq_int h0 h1, Gf_eq_int h0 h1]
  have hA : IntervalIntegrable (fun t => gam x (q2 - bel h t) - gam x (q2 / 2 - bel h t)) volume 0 1 :=
    intervalIntegrable_bel_comp h0 h1 (fun w => gam x (q2 - w) - gam x (q2 / 2 - w))
      ((gam_shift_cont x q2).sub (gam_shift_cont x (q2 / 2)))
  have hB : IntervalIntegrable (fun t => gam x (q1 - bel h t) - gam x (q1 / 2 - bel h t)) volume 0 1 :=
    intervalIntegrable_bel_comp h0 h1 (fun w => gam x (q1 - w) - gam x (q1 / 2 - w))
      ((gam_shift_cont x q1).sub (gam_shift_cont x (q1 / 2)))
  rw [← intervalIntegral.integral_sub hA hB]
  have hL : (q2 - q1) * (a - b / 2) / 2 =
      ∫ t in (0:ℝ)..1, ((q2 - q1) * a / 2 + (-(q2 - q1) * b / 2) * bel h t) := by
    rw [int_bel_affine h0 h1]; ring
  rw [hL]
  apply int_bel_mono h0 h1 (fun w => (q2 - q1) * a / 2 + (-(q2 - q1) * b / 2) * w)
    (fun w => gam x (q2 - w) - gam x (q2 / 2 - w) - (gam x (q1 - w) - gam x (q1 / 2 - w)))
    (by fun_prop)
    (((gam_shift_cont x q2).sub (gam_shift_cont x (q2 / 2))).sub
      ((gam_shift_cont x q1).sub (gam_shift_cont x (q1 / 2))))
  intro w hw
  rcases eq_or_lt_of_le h12 with heq | hlt
  · subst heq; simp
  have hc := chord_mono (gam_convex hx) (b1 := q1 / 2 - w) (b2 := q2 / 2 - w) (a1 := q1 - w)
    (a2 := q2 - w) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show q2 / 2 - w - (q1 / 2 - w) = (q2 - q1) / 2 by ring,
    show q2 - w - (q1 - w) = q2 - q1 by ring] at hc
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at hc
  have hch' := hch (q1 - w) (q2 - w) (by linarith [hw.2]) (by linarith) (by linarith [hw.1])
  have hpos : 0 < q2 - q1 := by linarith
  have : (gam x (q2 / 2 - w) - gam x (q1 / 2 - w)) ≤ (gam x (q2 - w) - gam x (q1 - w)) / 2 := by
    nlinarith
  nlinarith [mul_nonneg hpos.le hb, mul_nonneg (mul_nonneg hpos.le hb) hq1]

/-! ## dependence on the rival's threshold -/

/-- the expectation under `bel h` is Lipschitz in `h` for Lipschitz integrands. -/
lemma Ebel_lip_aux {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ t' ∈ Set.Icc (0:ℝ) 1, |f t - f t'| ≤ M * |t - t'|)
    {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') (h'1 : h' ≤ 1) :
    |(∫ t in (0:ℝ)..1, f (bel h t)) - ∫ t in (0:ℝ)..1, f (bel h' t)| ≤ M * |h - h'| := by
  rw [int_bel_comp h0 (by linarith) f hf, int_bel_comp (by linarith) h'1 f hf]
  have hsplit : (∫ t in h..1, f t) = (∫ t in h..h', f t) + ∫ t in h'..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have hI : (∫ t in h..h', f t) = (∫ t in h..h', (f t - f (h' / 2))) + (h' - h) * f (h' / 2) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const]
    simp
  have hbound : |∫ t in h..h', (f t - f (h' / 2))| ≤ (M * (h' / 2)) * |h' - h| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := h) (b := h')
      (f := fun t => f t - f (h' / 2)) (C := M * (h' / 2)) (by
        intro t ht
        rw [Set.uIoc_of_le hh] at ht
        have := hlip t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (h' / 2) ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs]
        calc |f t - f (h' / 2)| ≤ M * |t - h' / 2| := this
          _ ≤ M * (h' / 2) := by
            apply mul_le_mul_of_nonneg_left _ hM
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    simpa [Real.norm_eq_abs] using this
  have hpt := hlip (h / 2) ⟨by linarith, by linarith⟩ (h' / 2) ⟨by linarith, by linarith⟩
  rw [show h / 2 - h' / 2 = -((h' - h) / 2) by ring, abs_neg,
    abs_of_nonneg (by linarith : 0 ≤ (h' - h) / 2)] at hpt
  rw [abs_of_nonneg (by linarith : 0 ≤ h' - h)] at hbound
  rw [show h - h' = -(h' - h) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ h' - h)]
  rw [hsplit, hI]
  have e : h * f (h / 2) + ((∫ t in h..h', (f t - f (h' / 2))) + (h' - h) * f (h' / 2) +
      ∫ t in h'..1, f t) - (h' * f (h' / 2) + ∫ t in h'..1, f t) =
      h * (f (h / 2) - f (h' / 2)) + ∫ t in h..h', (f t - f (h' / 2)) := by ring
  rw [e]
  have h2 : |h * (f (h / 2) - f (h' / 2))| ≤ h * (M * ((h' - h) / 2)) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hpt h0
  calc _ ≤ |h * (f (h / 2) - f (h' / 2))| + |∫ t in h..h', (f t - f (h' / 2))| := abs_add_le _ _
    _ ≤ h * (M * ((h' - h) / 2)) + M * (h' / 2) * (h' - h) := add_le_add h2 hbound
    _ ≤ M * (h' - h) := by nlinarith [mul_nonneg hM (sub_nonneg.2 hh)]

lemma Ebel_lip {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ t' ∈ Set.Icc (0:ℝ) 1, |f t - f t'| ≤ M * |t - t'|)
    {h h' : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (h'0 : 0 ≤ h') (h'1 : h' ≤ 1) :
    |(∫ t in (0:ℝ)..1, f (bel h t)) - ∫ t in (0:ℝ)..1, f (bel h' t)| ≤ M * |h - h'| := by
  rcases le_total h h' with hh | hh
  · exact Ebel_lip_aux hf hM hlip h0 hh h'1
  · rw [abs_sub_comm, abs_sub_comm h]
    exact Ebel_lip_aux hf hM hlip h'0 hh h1

/-- the combined corner correction. -/
noncomputable def cor (x y : ℝ) : ℝ := co x y - cn x y

lemma cor_cont (x : ℝ) : Continuous (cor x) := by
  unfold cor co cn; fun_prop

lemma Gf_eq {x h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Gf x h q = q * (6 - 4 * x + 3 * q) / 36 +
      ∫ t in (0:ℝ)..1, (cor x (q - bel h t) - cor x (q / 2 - bel h t)) := by
  rw [Gf_eq_int h0 h1]
  have hpt : ∀ t, gam x (q - bel h t) - gam x (q / 2 - bel h t) =
      (q * (8 - 4 * x + 3 * q) / 36 + (-(q / 9)) * bel h t) +
        (cor x (q - bel h t) - cor x (q / 2 - bel h t)) := by
    intro t; rw [gam_decomp, gam_decomp]; unfold cor Qd; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (by
      apply intervalIntegrable_bel_comp h0 h1 (fun w => q * (8 - 4 * x + 3 * q) / 36 + (-(q / 9)) * w)
      fun_prop)
    (intervalIntegrable_bel_comp h0 h1 (fun w => cor x (q - w) - cor x (q / 2 - w))
      (((cor_cont x).comp (by fun_prop)).sub ((cor_cont x).comp (by fun_prop)))),
    int_bel_affine h0 h1]
  ring

set_option maxHeartbeats 1000000 in
lemma co_lip {x q t t' : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht0 : 0 ≤ t) (htt : t ≤ t') (ht1 : t' ≤ 1) :
    |(co x (q - t) - co x (q / 2 - t)) - (co x (q - t') - co x (q / 2 - t'))| ≤
      max (x / 3) (1 / 18) * (t' - t) := by
  have hM1 : x / 3 ≤ max (x / 3) (1 / 18) := le_max_left _ _
  have hM2 : 1 / 18 ≤ max (x / 3) (1 / 18) := le_max_right _ _
  set M := max (x / 3) (1 / 18)
  unfold co
  have hd : 0 ≤ t' - t := by linarith
  have hq1' : 0 ≤ 1 - q := by linarith
  have m1 : 0 ≤ (M - x / 3) * (t' - t) := mul_nonneg (by linarith) hd
  have m2 : 0 ≤ (M - 1 / 18) * (t' - t) := mul_nonneg (by linarith) hd
  have m3 : 0 ≤ (t' - t) * (1 - q) := mul_nonneg hd hq1'
  have m4 : 0 ≤ (t' - t) * q := mul_nonneg hd hq0
  set A1 := 1 + (q - t) - 4 * x with hA1
  set B1 := 1 + (q / 2 - t) - 4 * x with hB1
  set A2 := 1 + (q - t') - 4 * x with hA2
  set B2 := 1 + (q / 2 - t') - 4 * x with hB2
  rw [show 10 * x - 1 - (q - t) = 6 * x - A1 by rw [hA1]; ring,
    show 10 * x - 1 - (q / 2 - t) = 6 * x - B1 by rw [hB1]; ring,
    show 10 * x - 1 - (q - t') = 6 * x - A2 by rw [hA2]; ring,
    show 10 * x - 1 - (q / 2 - t') = 6 * x - B2 by rw [hB2]; ring]
  have eAB : A1 - B1 = q / 2 := by rw [hA1, hB1]; ring
  have eAA : A1 - A2 = t' - t := by rw [hA1, hA2]; ring
  have eBB : B1 - B2 = t' - t := by rw [hB1, hB2]; ring
  clear_value A1 B1 A2 B2
  rw [abs_le]
  rcases le_total A1 0 with a1 | a1
  · rw [max_eq_right a1, max_eq_right (by linarith : B1 ≤ 0), max_eq_right (by linarith : A2 ≤ 0),
      max_eq_right (by linarith : B2 ≤ 0)]
    constructor <;> nlinarith
  rcases le_total 0 B2 with b2 | b2
  · rw [max_eq_left a1, max_eq_left (by linarith : 0 ≤ B1), max_eq_left (by linarith : 0 ≤ A2),
      max_eq_left b2]
    have e : A1 * (6 * x - A1) / 18 - B1 * (6 * x - B1) / 18 - (A2 * (6 * x - A2) / 18 -
        B2 * (6 * x - B2) / 18) = -(q * (t' - t)) / 18 := by
      have : B1 = A1 - q / 2 := by linarith
      have : A2 = A1 - (t' - t) := by linarith
      have : B2 = A1 - q / 2 - (t' - t) := by linarith
      subst_vars; ring
    rw [e]; constructor <;> nlinarith
  rw [max_eq_left a1, max_eq_right b2]
  simp only [zero_mul, zero_div, sub_zero]
  rcases le_total B1 0 with b1 | b1 <;> rcases le_total A2 0 with a2 | a2
  · rw [max_eq_right b1, max_eq_right a2]
    simp only [zero_mul, zero_div, sub_zero]
    have hAd : A1 ≤ t' - t := by linarith
    have hAe : A1 ≤ q / 2 := by linarith
    have u1 : A1 * (6 * x - A1) ≤ 6 * x * (t' - t) := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 hAd), sq_nonneg A1]
    have u2 : A1 * A1 ≤ (t' - t) / 2 := by
      nlinarith [mul_le_mul hAd hAe a1 hd]
    constructor <;> nlinarith
  · rw [max_eq_right b1, max_eq_left a2]
    simp only [zero_mul, zero_div, sub_zero]
    have e : A1 * (6 * x - A1) - A2 * (6 * x - A2) = (t' - t) * (6 * x - A1 - A2) := by
      have : A2 = A1 - (t' - t) := by linarith
      subst_vars; ring
    have hAe : A1 ≤ q / 2 := by linarith
    have hA2e : A2 ≤ q / 2 := by linarith
    have l1 : 0 ≤ (t' - t) * (A1 + A2) := mul_nonneg hd (by linarith)
    have l2 : (t' - t) * (A1 + A2) ≤ (t' - t) * q := mul_le_mul_of_nonneg_left (by linarith) hd
    constructor <;> nlinarith
  · rw [max_eq_left b1, max_eq_right a2]
    simp only [zero_mul, zero_div, sub_zero]
    have e : A1 * (6 * x - A1) - B1 * (6 * x - B1) = q / 2 * (6 * x - A1 - B1) := by
      have : B1 = A1 - q / 2 := by linarith
      subst_vars; ring
    have hAd : A1 ≤ t' - t := by linarith
    have hed : q / 2 ≤ t' - t := by linarith
    have l1 : 0 ≤ q / 2 * (A1 + B1) := mul_nonneg (by linarith) (by linarith)
    have l2 : q / 2 * (A1 + B1) ≤ q / 2 * (2 * (t' - t)) := mul_le_mul_of_nonneg_left (by linarith)
      (by linarith)
    have l3 : x * (q / 2) ≤ x * (t' - t) := mul_le_mul_of_nonneg_left hed hx0
    have l4 : 0 ≤ x * q := mul_nonneg hx0 hq0
    rw [show A1 * (6 * x - A1) / 18 - B1 * (6 * x - B1) / 18 =
      (A1 * (6 * x - A1) - B1 * (6 * x - B1)) / 18 by ring, e]
    constructor <;> linarith
  · rw [max_eq_left b1, max_eq_left a2]
    have e : A1 * (6 * x - A1) / 18 - B1 * (6 * x - B1) / 18 - A2 * (6 * x - A2) / 18 =
        (6 * x * (-B2) + B2 ^ 2 - 2 * (q / 2) * (t' - t)) / 18 := by
      have : B1 = A1 - q / 2 := by linarith
      have : A2 = A1 - (t' - t) := by linarith
      have : B2 = A1 - q / 2 - (t' - t) := by linarith
      subst_vars; ring
    rw [e]
    have s1 : -B2 ≤ t' - t := by linarith
    have s2 : -B2 ≤ q / 2 := by linarith
    have l1 : (-B2) * (-B2) ≤ (-B2) * (q / 2) := mul_le_mul_of_nonneg_left s2 (by linarith)
    have l2 : (-B2) * (q / 2) ≤ (t' - t) * (q / 2) := mul_le_mul_of_nonneg_right s1 (by linarith)
    have l3 : x * (-B2) ≤ x * (t' - t) := mul_le_mul_of_nonneg_left s1 hx0
    have l4 : 0 ≤ x * (-B2) := mul_nonneg hx0 (by linarith)
    have l5 : 0 ≤ (-B2) * (-B2) := mul_self_nonneg _
    have e2 : B2 ^ 2 = (-B2) * (-B2) := by ring
    rw [e2]
    constructor <;> linarith

end BBDLib

-- ===== GamH =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma sqp_lip {v e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d) :
    0 ≤ ((max (v + d + e) 0) ^ 2 - (max (v + d) 0) ^ 2) - ((max (v + e) 0) ^ 2 - (max v 0) ^ 2) ∧
    ((max (v + d + e) 0) ^ 2 - (max (v + d) 0) ^ 2) - ((max (v + e) 0) ^ 2 - (max v 0) ^ 2)
      ≤ 2 * e * d := by
  simp only [max_def]
  split_ifs <;> constructor <;> nlinarith [mul_nonneg he hd]

lemma cn_lip {x q t t' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (htt : t ≤ t') :
    |(cn x (q - t) - cn x (q / 2 - t)) - (cn x (q - t') - cn x (q / 2 - t'))| ≤
      1 / 18 * (t' - t) := by
  unfold cn
  have h := sqp_lip (v := 4 * x - 3 - q + t) (e := q / 2) (d := t' - t) (by linarith) (by linarith)
  rw [show 4 * x - 3 - q + t + (t' - t) + q / 2 = 4 * x - 3 - (q / 2 - t') by ring,
    show 4 * x - 3 - q + t + (t' - t) = 4 * x - 3 - (q - t') by ring,
    show 4 * x - 3 - q + t + q / 2 = 4 * x - 3 - (q / 2 - t) by ring,
    show 4 * x - 3 - q + t = 4 * x - 3 - (q - t) by ring] at h
  rw [abs_le]
  have hqd : q / 2 * (t' - t) ≤ 1 / 2 * (t' - t) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  constructor <;> nlinarith [h.1, h.2]

/-- Lipschitz bound of the disclosure gain in the rival's threshold. -/
noncomputable def be (x : ℝ) : ℝ := if x < 1 / 2 then max (x / 3) (1 / 18) else 1 / 18

/-- slope lower bound of the disclosure gain in the own threshold. -/
noncomputable def al (x : ℝ) : ℝ :=
  if x ≤ 2 / 7 then (5 - 8 * x) / 36 else if x ≤ 1 / 2 then (3 - 2 * x) / 18
  else max ((3 - 2 * x) / 18) ((1 + 4 * x) / 36)

lemma be_nonneg (x : ℝ) : 0 ≤ be x := by
  unfold be; split_ifs
  · exact le_trans (by norm_num) (le_max_right _ _)
  · norm_num

lemma be_le {x : ℝ} (hx : x ≤ 1) : be x ≤ 1 / 3 := by
  unfold be; split_ifs
  · exact max_le (by linarith) (by norm_num)
  · norm_num

lemma al_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 / 18 ≤ al x := by
  unfold al; split_ifs
  · linarith
  · linarith
  · rcases le_total x (5 / 8) with h1 | h1
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)

lemma Gf_lip {x q h h' : ℝ} (hx0 : 0 ≤ x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (h'0 : 0 ≤ h') (h'1 : h' ≤ 1) : |Gf x h q - Gf x h' q| ≤ be x * |h - h'| := by
  rw [Gf_eq h0 h1, Gf_eq h'0 h'1]
  have hf : Continuous (fun t => cor x (q - t) - cor x (q / 2 - t)) :=
    ((cor_cont x).comp (by fun_prop)).sub ((cor_cont x).comp (by fun_prop))
  have key := Ebel_lip hf (be_nonneg x) (fun t ht t' ht' => by
    have main : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 →
        |(cor x (q - s) - cor x (q / 2 - s)) - (cor x (q - s') - cor x (q / 2 - s'))|
          ≤ be x * (s' - s) := by
      intro s s' hs0 hss hs1
      unfold cor be
      split_ifs with hx
      · rw [cn_zero hx.le (by linarith), cn_zero hx.le (by linarith), cn_zero hx.le (by linarith),
          cn_zero hx.le (by linarith)]
        simp only [sub_zero]
        exact co_lip hx0 hx.le hq0 hq1 hs0 hss hs1
      · push Not at hx
        rw [co_zero hx (by linarith), co_zero hx (by linarith), co_zero hx (by linarith),
          co_zero hx (by linarith)]
        have := cn_lip (x := x) hq0 hq1 hss
        rw [show (0 - cn x (q - s) - (0 - cn x (q / 2 - s)) -
            (0 - cn x (q - s') - (0 - cn x (q / 2 - s')))) =
            -((cn x (q - s) - cn x (q / 2 - s)) - (cn x (q - s') - cn x (q / 2 - s'))) by ring,
          abs_neg]
        exact this
    rcases le_total t t' with htt | htt
    · have hab : |t - t'| = t' - t := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [hab]; exact main t t' ht.1 htt ht'.2
    · have hab : |t - t'| = t - t' := abs_of_nonneg (by linarith)
      rw [hab, abs_sub_comm]; exact main t' t ht'.1 htt ht.2) h0 h1 h'0 h'1
  rw [show q * (6 - 4 * x + 3 * q) / 36 +
      (∫ t in (0:ℝ)..1, (cor x (q - bel h t) - cor x (q / 2 - bel h t))) -
      (q * (6 - 4 * x + 3 * q) / 36 +
      ∫ t in (0:ℝ)..1, (cor x (q - bel h' t) - cor x (q / 2 - bel h' t))) =
      (∫ t in (0:ℝ)..1, (cor x (q - bel h t) - cor x (q / 2 - bel h t))) -
      ∫ t in (0:ℝ)..1, (cor x (q - bel h' t) - cor x (q / 2 - bel h' t)) by ring]
  exact key

lemma Gf_slope_al {x h q1 q2 : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hq1 : 0 ≤ q1) (h12 : q1 ≤ q2) (hq2 : q2 ≤ 1) :
    (q2 - q1) * al x ≤ Gf x h q2 - Gf x h q1 := by
  unfold al
  split_ifs with ha hb
  · have := Gf_slope (a := (3 - 4 * x) / 9) (b := 1 / 9) hx0 h0 h1 (by norm_num)
      (fun y1 y2 hy1 hy12 _ => chord_i hx0 (by linarith) hy1 hy12) hq1 h12 hq2
    linarith
  · have := Gf_slope (a := (4 - 2 * x) / 9) (b := 2 / 9) hx0 h0 h1 (by norm_num)
      (fun y1 y2 hy1 hy12 hy2 => chord_ii (by linarith) hb hy1 hy12 hy2) hq1 h12 hq2
    linarith
  · push Not at hb
    have h3 := Gf_slope (a := (4 - 2 * x) / 9) (b := 2 / 9) hx0 h0 h1 (by norm_num)
      (fun y1 y2 _ hy12 hy2 => chord_iii hb.le hy12 hy2) hq1 h12 hq2
    have h4 := Gf_slope (a := (1 + 2 * x) / 9) (b := 1 / 9) hx0 h0 h1 (by norm_num)
      (fun y1 y2 _ hy12 hy2 => chord_iv hb.le hy12 hy2) hq1 h12 hq2
    rcases le_total ((3 - 2 * x) / 18) ((1 + 4 * x) / 36) with hm | hm
    · rw [max_eq_right hm]; linarith
    · rw [max_eq_left hm]; linarith

/-- the composite contraction estimate. -/
lemma contr {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    be x * be (1 - x) ≤ 3 / 4 * (al x * al (1 - x)) := by
  unfold be al
  rcases lt_trichotomy x (1 / 2) with h | h | h
  · have n1 : ¬ (1 - x < 1 / 2) := by linarith
    have n2 : ¬ (1 - x ≤ 2 / 7) := by linarith
    have n3 : ¬ (1 - x ≤ 1 / 2) := by linarith
    simp only [h, h.le, n1, n2, n3, if_true, if_false]
    have hm2 : (1 + 4 * (1 - x)) / 36 ≤ max ((3 - 2 * (1 - x)) / 18) ((1 + 4 * (1 - x)) / 36) :=
      le_max_right _ _
    have hm1 : (3 - 2 * (1 - x)) / 18 ≤ max ((3 - 2 * (1 - x)) / 18) ((1 + 4 * (1 - x)) / 36) :=
      le_max_left _ _
    rcases le_total (x / 3) (1 / 18) with hb | hb
    · rw [max_eq_right hb]
      split_ifs with h27
      · nlinarith
      · nlinarith
    · rw [max_eq_left hb]
      split_ifs with h27
      · nlinarith
      · nlinarith
  · subst h; norm_num
  · have n1 : ¬ (x < 1 / 2) := by linarith
    have n2 : ¬ (x ≤ 2 / 7) := by linarith
    have n3 : ¬ (x ≤ 1 / 2) := by linarith
    have p1 : 1 - x < 1 / 2 := by linarith
    have p3 : 1 - x ≤ 1 / 2 := by linarith
    simp only [n1, n2, n3, p1, p3, if_true, if_false]
    have hm2 : (1 + 4 * x) / 36 ≤ max ((3 - 2 * x) / 18) ((1 + 4 * x) / 36) := le_max_right _ _
    have hm1 : (3 - 2 * x) / 18 ≤ max ((3 - 2 * x) / 18) ((1 + 4 * x) / 36) := le_max_left _ _
    rcases le_total ((1 - x) / 3) (1 / 18) with hb | hb
    · rw [max_eq_right hb]
      split_ifs with h27
      · nlinarith
      · nlinarith
    · rw [max_eq_left hb]
      split_ifs with h27
      · nlinarith
      · nlinarith

end BBDLib

-- ===== Root =====

namespace BBDLib

open Classical in
/-- clamped root: `1` if `F 1 ≤ c`, otherwise a solution of `F q = c` in `[0,1]`. -/
noncomputable def croot (F : ℝ → ℝ) (c : ℝ) : ℝ :=
  if F 1 ≤ c then 1 else if h : ∃ q ∈ Set.Icc (0:ℝ) 1, F q = c then h.choose else 0

lemma croot_spec {F : ℝ → ℝ} {c : ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) (h0 : F 0 ≤ c) :
    croot F c ∈ Set.Icc (0:ℝ) 1 ∧ ((F 1 ≤ c ∧ croot F c = 1) ∨ F (croot F c) = c) := by
  unfold croot
  split_ifs with h1 h2
  · exact ⟨⟨zero_le_one, le_rfl⟩, Or.inl ⟨h1, rfl⟩⟩
  · exact ⟨h2.choose_spec.1, Or.inr h2.choose_spec.2⟩
  · exfalso; apply h2
    push Not at h1
    obtain ⟨q, hq, hq'⟩ := intermediate_value_Icc zero_le_one hF ⟨h0, h1.le⟩
    exact ⟨q, hq, hq'⟩

/-- Lipschitz dependence of the clamped root on the function. -/
lemma croot_lip {F G : ℝ → ℝ} {c α ε : ℝ} (hα : 0 < α)
    (hFc : ContinuousOn F (Set.Icc 0 1)) (hGc : ContinuousOn G (Set.Icc 0 1))
    (hF0 : F 0 ≤ c) (hG0 : G 0 ≤ c)
    (hsF : ∀ q1 q2 : ℝ, 0 ≤ q1 → q1 ≤ q2 → q2 ≤ 1 → (q2 - q1) * α ≤ F q2 - F q1)
    (hsG : ∀ q1 q2 : ℝ, 0 ≤ q1 → q1 ≤ q2 → q2 ≤ 1 → (q2 - q1) * α ≤ G q2 - G q1)
    (hε : ∀ q ∈ Set.Icc (0:ℝ) 1, |F q - G q| ≤ ε) :
    |croot F c - croot G c| ≤ ε / α := by
  obtain ⟨⟨r0, r1⟩, hr⟩ := croot_spec hFc hF0
  obtain ⟨⟨s0, s1⟩, hs⟩ := croot_spec hGc hG0
  set r := croot F c
  set s := croot G c
  rw [le_div_iff₀ hα]
  have hεr := abs_le.1 (hε r ⟨r0, r1⟩)
  have hεs := abs_le.1 (hε s ⟨s0, s1⟩)
  have hε1 := abs_le.1 (hε 1 ⟨zero_le_one, le_rfl⟩)
  rcases le_total r s with hrs | hrs
  · rw [abs_of_nonpos (by linarith), neg_sub]
    have := hsF r s r0 hrs s1
    rcases hr with ⟨h1, hr1⟩ | hr
    · rw [hr1] at hrs ⊢
      have : s = 1 := le_antisymm s1 hrs
      rw [this]; simp; linarith
    · rcases hs with ⟨h1, hs1⟩ | hs
      · -- s = 1, r interior
        have := hsG r s r0 hrs s1
        rw [hs1] at this ⊢
        linarith
      · linarith
  · rw [abs_of_nonneg (by linarith)]
    have := hsG s r s0 hrs r1
    rcases hs with ⟨h1, hs1⟩ | hs
    · rw [hs1] at hrs ⊢
      have : r = 1 := le_antisymm r1 hrs
      rw [this]; simp; linarith
    · rcases hr with ⟨h1, hr1⟩ | hr
      · have := hsF s r s0 hrs r1
        rw [hr1] at this ⊢
        linarith
      · linarith

/-- the threshold best-response property of a clamped root of `R q - R (q/2)`. -/
lemma thr_of_root {R : ℝ → ℝ} {c h : ℝ}
    (hR : ∀ s1 s2 : ℝ, 0 ≤ s1 → s1 ≤ s2 → s2 ≤ 1 → R s1 ≤ R s2)
    (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hr : (R 1 - R (1 / 2) ≤ c ∧ h = 1) ∨ R h - R (h / 2) = c) :
    ∀ q ∈ Set.Icc (0:ℝ) 1, (h < q → R (h / 2) ≤ R q - c) ∧ (q < h → R q - c ≤ R (h / 2)) := by
  intro q hq
  rcases hr with ⟨hc, rfl⟩ | hr
  · refine ⟨fun hlt => absurd hq.2 (not_le.2 hlt), fun _ => ?_⟩
    have := hR q 1 hq.1 hq.2 le_rfl
    linarith
  · constructor
    · intro hlt
      have := hR h q h0 hlt.le hq.2
      linarith
    · intro hlt
      have := hR q h hq.1 hlt.le h1
      linarith

end BBDLib

-- ===== Sel =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma Rf_eq {x h s : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Rf x h s = h * gam x (s - h / 2) + ∫ t in h..1, gam x (s - t) := by
  unfold Rf; exact int_bel_comp h0 h1 (fun w => gam x (s - w)) (gam_shift_cont x s)

lemma Rf_cont (x : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : Continuous (fun s => Rf x h s) := by
  have e : (fun s => Rf x h s) = fun s => h * gam x (s - h / 2) + ∫ t in h..1, gam x (s - t) :=
    funext fun s => Rf_eq h0 h1
  rw [e]
  have hc : Continuous (Function.uncurry fun s t => gam x (s - t)) := by
    have : Continuous (fun p : ℝ × ℝ => gam x (p.1 - p.2)) := (gam_cont1 x).comp (by fun_prop)
    exact this
  have h3 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc h 1
  have h2 : Continuous fun s => gam x (s - h / 2) := (gam_cont1 x).comp (by fun_prop)
  exact (continuous_const.mul h2).add h3

lemma Rf_mono {x h s1 s2 : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs1 : 0 ≤ s1)
    (hs : s1 ≤ s2) : Rf x h s1 ≤ Rf x h s2 := by
  unfold Rf
  exact int_bel_mono h0 h1 (fun w => gam x (s1 - w)) (fun w => gam x (s2 - w))
    (gam_shift_cont x s1) (gam_shift_cont x s2)
    (fun t ht => gam_mono hx (by linarith [ht.2]) (by linarith))

lemma Gf_contOn (x : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ContinuousOn (fun q => Gf x h q) (Set.Icc 0 1) := by
  have : Continuous (fun q => Gf x h q) := by
    unfold Gf
    exact (Rf_cont x h0 h1).sub ((Rf_cont x h0 h1).comp (continuous_id.div_const 2))
  exact this.continuousOn

lemma Gf_zero (x h : ℝ) : Gf x h 0 = 0 := by unfold Gf; simp

/-- the disclosure best response (clamped root of `Gf = c`). -/
noncomputable def br (c x h : ℝ) : ℝ := croot (fun q => Gf x h q) c

lemma br_spec {c x h : ℝ} (hc : 0 < c) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    br c x h ∈ Set.Icc (0:ℝ) 1 ∧
      ((Gf x h 1 ≤ c ∧ br c x h = 1) ∨ Gf x h (br c x h) = c) :=
  croot_spec (Gf_contOn x h0 h1) (by rw [Gf_zero]; exact hc.le)

lemma br_lip {c x h h' : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (h'0 : 0 ≤ h') (h'1 : h' ≤ 1) : |br c x h - br c x h'| ≤ be x / al x * |h - h'| := by
  have hal : 0 < al x := by linarith [al_ge hx0 hx1]
  have := croot_lip (c := c) hal (Gf_contOn x h0 h1) (Gf_contOn x h'0 h'1)
    (by rw [Gf_zero]; exact hc.le) (by rw [Gf_zero]; exact hc.le)
    (fun q1 q2 a b d => Gf_slope_al hx0 hx1 h0 h1 a b d)
    (fun q1 q2 a b d => Gf_slope_al hx0 hx1 h'0 h'1 a b d)
    (fun q hq => Gf_lip hx0 hq.1 hq.2 h0 h1 h'0 h'1)
  calc |br c x h - br c x h'| ≤ be x * |h - h'| / al x := this
    _ = be x / al x * |h - h'| := by ring

lemma ratio_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : be x / al x ≤ 6 := by
  have hal := al_ge hx0 hx1
  rw [div_le_iff₀ (by linarith)]
  linarith [be_le hx1]

lemma gam_unif : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ x0 ∈ Set.Icc (0:ℝ) 1,
    |x - x0| < δ → ∀ y ∈ Set.Icc (-1:ℝ) 1, |gam x y - gam x0 y| < ε := by
  intro ε hε
  have hK : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous gam_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, H⟩ := hu ε hε
  refine ⟨δ, hδ, fun x hx x0 hx0 hxx y hy => ?_⟩
  have := H (x, y) ⟨hx, hy⟩ (x0, y) ⟨hx0, hy⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hxx hδ)
  rwa [Real.dist_eq] at this

lemma Rf_unif : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ x0 ∈ Set.Icc (0:ℝ) 1,
    |x - x0| < δ → ∀ h ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
      |Rf x h s - Rf x0 h s| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := gam_unif ε hε
  refine ⟨δ, hδ, fun x hx x0 hx0 hxx h hh s hs => ?_⟩
  have hy : ∀ t ∈ Set.Icc (0:ℝ) 1, s - t ∈ Set.Icc (-1:ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
  unfold Rf
  rw [abs_le]; constructor
  · have := int_bel_sub_le hh.1 hh.2 (fun w => gam x0 (s - w)) (fun w => gam x (s - w))
      (gam_shift_cont x0 s) (gam_shift_cont x s) ε (fun t ht => by
        have := H x hx x0 hx0 hxx (s - t) (hy t ht)
        have := (abs_lt.1 this).1; show gam x0 (s - t) - gam x (s - t) ≤ ε; linarith)
    beta_reduce at this; linarith
  · have := int_bel_sub_le hh.1 hh.2 (fun w => gam x (s - w)) (fun w => gam x0 (s - w))
      (gam_shift_cont x s) (gam_shift_cont x0 s) ε (fun t ht => by
        have := H x hx x0 hx0 hxx (s - t) (hy t ht)
        have := (abs_lt.1 this).2; show gam x (s - t) - gam x0 (s - t) ≤ ε; linarith)
    beta_reduce at this; linarith

lemma br_unif {c : ℝ} (hc : 0 < c) : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ x0 ∈ Set.Icc (0:ℝ) 1, |x - x0| < δ → ∀ h ∈ Set.Icc (0:ℝ) 1,
      |br c x h - br c x0 h| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Rf_unif (ε / 36) (by positivity)
  refine ⟨δ, hδ, fun x hx x0 hx0 hxx h hh => ?_⟩
  have hsl : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ q1 q2 : ℝ, 0 ≤ q1 → q1 ≤ q2 → q2 ≤ 1 →
      (q2 - q1) * (1 / 18) ≤ Gf y h q2 - Gf y h q1 := by
    intro y hy q1 q2 a b d
    have := Gf_slope_al hy.1 hy.2 hh.1 hh.2 a b d
    have := al_ge hy.1 hy.2
    nlinarith
  have := croot_lip (c := c) (α := 1 / 18) (ε := ε / 18) (by norm_num) (Gf_contOn x hh.1 hh.2)
    (Gf_contOn x0 hh.1 hh.2) (by rw [Gf_zero]; exact hc.le) (by rw [Gf_zero]; exact hc.le)
    (hsl x hx) (hsl x0 hx0) (fun q hq => by
      have e1 := H x hx x0 hx0 hxx h hh q hq
      have e2 := H x hx x0 hx0 hxx h hh (q / 2) ⟨by linarith [hq.1], by linarith [hq.2]⟩
      unfold Gf
      rw [abs_le] at e1 e2 ⊢
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2])
  unfold br
  calc _ ≤ ε / 18 / (1 / 18) := this
    _ = ε := by ring

/-- the composite best response for firm B's threshold. -/
noncomputable def T (c x h : ℝ) : ℝ := br c (1 - x) (br c x h)

lemma T_mem {c x h : ℝ} (hc : 0 < c) (h0 : 0 ≤ h) (h1 : h ≤ 1) : T c x h ∈ Set.Icc (0:ℝ) 1 := by
  have ha := (br_spec (x := x) hc h0 h1).1
  exact (br_spec (x := 1 - x) hc ha.1 ha.2).1

lemma T_lip {c x h h' : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (h'0 : 0 ≤ h') (h'1 : h' ≤ 1) : |T c x h - T c x h'| ≤ 3 / 4 * |h - h'| := by
  have ha := (br_spec (x := x) hc h0 h1).1
  have ha' := (br_spec (x := x) hc h'0 h'1).1
  have l1 := br_lip (x := x) hc hx0 hx1 h0 h1 h'0 h'1
  have l2 := br_lip (x := 1 - x) hc (by linarith) (by linarith) ha.1 ha.2 ha'.1 ha'.2
  have hal := al_ge hx0 hx1
  have hal' := al_ge (x := 1 - x) (by linarith) (by linarith)
  have hk := contr hx0 hx1
  have r1 : 0 ≤ be x / al x := div_nonneg (be_nonneg x) (by linarith)
  have r2 : 0 ≤ be (1 - x) / al (1 - x) := div_nonneg (be_nonneg _) (by linarith)
  have hprod : be (1 - x) / al (1 - x) * (be x / al x) ≤ 3 / 4 := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; linarith
  unfold T
  calc |br c (1 - x) (br c x h) - br c (1 - x) (br c x h')|
      ≤ be (1 - x) / al (1 - x) * |br c x h - br c x h'| := l2
    _ ≤ be (1 - x) / al (1 - x) * (be x / al x * |h - h'|) :=
        mul_le_mul_of_nonneg_left l1 r2
    _ = (be (1 - x) / al (1 - x) * (be x / al x)) * |h - h'| := by ring
    _ ≤ 3 / 4 * |h - h'| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

lemma lip_contOn {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a - f b| ≤ K * |a - b|) :
    ContinuousOn f (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / (K + 1), by positivity, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  calc |f a - f b| ≤ K * |a - b| := h a ha b hb
    _ ≤ (K + 1) * |a - b| := by nlinarith [abs_nonneg (a - b)]
    _ < (K + 1) * (ε / (K + 1)) := by apply mul_lt_mul_of_pos_left hab; linarith
    _ = ε := by field_simp

lemma T_fix_exists {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ h ∈ Set.Icc (0:ℝ) 1, T c x h = h := by
  have hcont : ContinuousOn (fun h => T c x h - h) (Set.Icc 0 1) :=
    (lip_contOn (by norm_num : (0:ℝ) ≤ 3 / 4)
      (fun a ha b hb => T_lip hc hx0 hx1 ha.1 ha.2 hb.1 hb.2)).sub continuousOn_id
  have h0 : 0 ≤ T c x 0 - 0 := by have := (T_mem (x := x) hc le_rfl zero_le_one).1; linarith
  have h1 : T c x 1 - 1 ≤ 0 := by have := (T_mem (x := x) hc zero_le_one le_rfl).2; linarith
  obtain ⟨h, hh, hh'⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1, h0⟩
  exact ⟨h, hh, by simpa [sub_eq_zero] using hh'⟩

open Classical in
/-- the selected equilibrium threshold of firm B. -/
noncomputable def qbS (c x : ℝ) : ℝ :=
  if h : ∃ h ∈ Set.Icc (0:ℝ) 1, T c x h = h then h.choose else 0

/-- the selected equilibrium threshold of firm A. -/
noncomputable def qaS (c x : ℝ) : ℝ := br c x (qbS c x)

lemma qbS_spec {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    qbS c x ∈ Set.Icc (0:ℝ) 1 ∧ T c x (qbS c x) = qbS c x := by
  have hex := T_fix_exists hc hx0 hx1
  unfold qbS; rw [dif_pos hex]; exact hex.choose_spec

lemma qbS_cont {c : ℝ} (hc : 0 < c) : ContinuousOn (qbS c) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x0 hx0 ε hε
  obtain ⟨δ, hδ, H⟩ := br_unif hc (ε / 32) (by positivity)
  refine ⟨δ, hδ, fun x hx hxx => ?_⟩
  rw [Real.dist_eq] at hxx ⊢
  obtain ⟨hm, hfix⟩ := qbS_spec hc hx.1 hx.2
  obtain ⟨hm0, hfix0⟩ := qbS_spec hc hx0.1 hx0.2
  set h := qbS c x
  set h0 := qbS c x0
  have l1 := T_lip hc hx.1 hx.2 hm.1 hm.2 hm0.1 hm0.2
  have ha0 := (br_spec (x := x0) hc hm0.1 hm0.2).1
  have ha := (br_spec (x := x) hc hm0.1 hm0.2).1
  have d1 := H x hx x0 hx0 hxx h0 hm0
  have hxx' : |(1 - x) - (1 - x0)| < δ := by
    rw [show (1 - x) - (1 - x0) = -(x - x0) by ring, abs_neg]; exact hxx
  have d2 := H (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (1 - x0)
    ⟨by linarith [hx0.2], by linarith [hx0.1]⟩ hxx' _ ha0
  have l2 := br_lip (x := 1 - x) hc (by linarith [hx.2]) (by linarith [hx.1]) ha.1 ha.2 ha0.1 ha0.2
  have r := ratio_le (x := 1 - x) (by linarith [hx.2]) (by linarith [hx.1])
  have l3 : |T c x h0 - T c x0 h0| ≤ 7 * (ε / 32) := by
    unfold T
    calc |br c (1 - x) (br c x h0) - br c (1 - x0) (br c x0 h0)|
        ≤ |br c (1 - x) (br c x h0) - br c (1 - x) (br c x0 h0)| +
          |br c (1 - x) (br c x0 h0) - br c (1 - x0) (br c x0 h0)| := abs_sub_le _ _ _
      _ ≤ be (1 - x) / al (1 - x) * |br c x h0 - br c x0 h0| + ε / 32 := add_le_add l2 d2
      _ ≤ 6 * (ε / 32) + ε / 32 := by
          have := mul_le_mul r d1 (abs_nonneg _) (by norm_num)
          linarith
      _ = 7 * (ε / 32) := by ring
  have key : |h - h0| ≤ 3 / 4 * |h - h0| + 7 * (ε / 32) := by
    calc |h - h0| = |T c x h - T c x0 h0| := by rw [hfix, hfix0]
      _ ≤ |T c x h - T c x h0| + |T c x h0 - T c x0 h0| := abs_sub_le _ _ _
      _ ≤ 3 / 4 * |h - h0| + 7 * (ε / 32) := add_le_add l1 l3
  linarith

lemma qaS_mem {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    qaS c x ∈ Set.Icc (0:ℝ) 1 := by
  have := (qbS_spec hc hx0 hx1).1
  exact (br_spec hc this.1 this.2).1

lemma qaS_cont {c : ℝ} (hc : 0 < c) : ContinuousOn (qaS c) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x0 hx0 ε hε
  obtain ⟨δ1, hδ1, H1⟩ := Metric.continuousOn_iff.1 (qbS_cont hc) x0 hx0 (ε / 13) (by positivity)
  obtain ⟨δ2, hδ2, H2⟩ := br_unif hc (ε / 2) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hxx => ?_⟩
  have hb := H1 x hx (lt_of_lt_of_le hxx (min_le_left _ _))
  rw [Real.dist_eq] at hxx hb ⊢
  have hxx2 : |x - x0| < δ2 := lt_of_lt_of_le hxx (min_le_right _ _)
  obtain ⟨hm, -⟩ := qbS_spec hc hx.1 hx.2
  obtain ⟨hm0, -⟩ := qbS_spec hc hx0.1 hx0.2
  have l1 := br_lip (x := x) hc hx.1 hx.2 hm.1 hm.2 hm0.1 hm0.2
  have l2 := H2 x hx x0 hx0 hxx2 _ hm0
  have r := ratio_le hx.1 hx.2
  unfold qaS
  calc |br c x (qbS c x) - br c x0 (qbS c x0)|
      ≤ |br c x (qbS c x) - br c x (qbS c x0)| + |br c x (qbS c x0) - br c x0 (qbS c x0)| :=
        abs_sub_le _ _ _
    _ ≤ be x / al x * |qbS c x - qbS c x0| + ε / 2 := add_le_add l1 l2
    _ ≤ 6 * (ε / 13) + ε / 2 := by
        have := mul_le_mul r hb.le (abs_nonneg _) (by norm_num)
        linarith
    _ < ε := by linarith

end BBDLib

-- ===== SelEq =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

/-- the selected second-period profile at share `x`. -/
noncomputable def selP (c x : ℝ) : ProfileU where
  qa := qaS c x
  qb := qbS c x
  σA := fun u w => (po x (1 + u - w), pn x (1 + u - w))
  σB := fun u w => (pn (1 - x) (1 + w - u), po (1 - x) (1 + w - u))

lemma selNashA {c x : ℝ} (hx0 : 0 ≤ x) : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
    BBDisclosure.Stage2.IsTurfNashA x u w ((selP c x).σA u w) := by
  intro u hu w hw
  have hK : 0 ≤ 1 + u - w := by linarith [hu.1, hw.2]
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h
    have e : ∀ a b : ℝ, xaTurf 0 a b u w = 0 := fun a b => by
      unfold xaTurf; exact min_eq_left (le_max_left _ _)
    refine ⟨po_nonneg le_rfl hK, pn_nonneg _ _, fun p' _ => ?_, fun p' _ => ?_⟩
    · simp [revAturfA, e]
    · simp [revBturfA, e]
  · exact nashA_exists x u w h hK

lemma selNashB {c x : ℝ} (hx1 : x ≤ 1) : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
    BBDisclosure.Stage2.IsTurfNashB x u w ((selP c x).σB u w) := by
  intro u hu w hw
  have hK : 0 ≤ 1 + w - u := by linarith [hu.2, hw.1]
  rcases eq_or_lt_of_le hx1 with h | h
  · subst h
    have e : ∀ a b : ℝ, xbTurf 1 a b u w = 1 := fun a b => by
      unfold xbTurf; exact min_eq_left (le_max_left _ _)
    refine ⟨pn_nonneg _ _, po_nonneg (by norm_num) hK, fun p' _ => ?_, fun p' _ => ?_⟩
    · simp [revAturfB, e]
    · simp [revBturfB, e]
  · exact nashB_exists x u w h hK

lemma revA_sumN {x : ℝ} {σA σB : ℝ → ℝ → ℝ × ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hNA : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      BBDisclosure.Stage2.IsTurfNashA x u w (σA u w))
    (hNB : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      BBDisclosure.Stage2.IsTurfNashB x u w (σB u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    revAturfA x u w (σA u w) + revAturfB x u w (σB u w) = gA x u w := by
  unfold gA
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · subst h0
    have e1 : revAturfA 0 u w (σA u w) = 0 := by
      unfold revAturfA xaTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σB_eq (by norm_num) σB hNB hu hw, revAB_val _ _ _ (by norm_num)
      (by linarith [hu.2, hw.1]), ro_zero (by linarith [hu.1, hw.2])]
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · subst h1
    have e1 : revAturfB 1 u w (σB u w) = 0 := by
      unfold revAturfB xbTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σA_eq (by norm_num) σA hNA hu hw, revAA_val _ _ _ (by norm_num)
      (by linarith [hu.1, hw.2]), sub_self, rn_zero (by linarith [hu.2, hw.1])]
  rw [σA_eq h0 σA hNA hu hw, σB_eq h1 σB hNB hu hw,
    revAA_val _ _ _ h0 (by linarith [hu.1, hw.2]), revAB_val _ _ _ h1 (by linarith [hu.2, hw.1])]

lemma revB_sumN {x : ℝ} {σA σB : ℝ → ℝ → ℝ × ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hNA : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      BBDisclosure.Stage2.IsTurfNashA x u w (σA u w))
    (hNB : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      BBDisclosure.Stage2.IsTurfNashB x u w (σB u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    revBturfA x u w (σA u w) + revBturfB x u w (σB u w) = gB x u w := by
  unfold gB
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · subst h0
    have e1 : revBturfA 0 u w (σA u w) = 0 := by
      unfold revBturfA xaTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σB_eq (by norm_num) σB hNB hu hw, revBB_val _ _ _ (by norm_num)
      (by linarith [hu.2, hw.1]), rn_zero (by linarith [hu.1, hw.2])]
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · subst h1
    have e1 : revBturfB 1 u w (σB u w) = 0 := by
      unfold revBturfB xbTurf; rw [min_eq_left (le_max_left _ _)]; ring
    rw [e1, σA_eq (by norm_num) σA hNA hu hw, revBA_val _ _ _ (by norm_num)
      (by linarith [hu.1, hw.2]), sub_self, ro_zero (by linarith [hu.2, hw.1])]
  rw [σA_eq h0 σA hNA hu hw, σB_eq h1 σB hNB hu hw,
    revBA_val _ _ _ h0 (by linarith [hu.1, hw.2]), revBB_val _ _ _ h1 (by linarith [hu.2, hw.1])]

lemma intA_Rf (x h q : ℝ) : ∫ t in (0:ℝ)..1, gA x q (bel h t) = Rf x h q := by
  unfold Rf; congr 1; funext t; rw [gA_eq_gam]

lemma intB_Rf (x h q : ℝ) : ∫ t in (0:ℝ)..1, gB x (bel h t) q = Rf (1 - x) h q := by
  unfold Rf; congr 1; funext t; rw [gB_eq_gam]

lemma selEq {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsStage2EqU c x (selP c x) := by
  obtain ⟨hbm, hfix⟩ := qbS_spec hc hx0 hx1
  have ham := qaS_mem hc hx0 hx1
  have hNA := selNashA (c := c) hx0
  have hNB := selNashB (c := c) hx1
  refine ⟨ham, hbm, hNA, hNB, ?_, ?_⟩
  · have hD : ∀ q ∈ Set.Icc (0:ℝ) 1, (∫ qb in (0 : ℝ)..1,
        (revAturfA x q (bel (selP c x).qb qb) ((selP c x).σA q (bel (selP c x).qb qb)) +
          revAturfB x q (bel (selP c x).qb qb) ((selP c x).σB q (bel (selP c x).qb qb)))) =
        Rf x (qbS c x) q := by
      intro q hq
      rw [← intA_Rf]
      apply intervalIntegral.integral_congr
      intro t ht
      exact revA_sumN hx0 hx1 hNA hNB hq (bel_mem' hbm.1 hbm.2 ht)
    have hr := (br_spec (x := x) hc hbm.1 hbm.2).2
    have key := thr_of_root (R := Rf x (qbS c x)) (c := c) (h := qaS c x)
      (fun s1 s2 a b _ => Rf_mono hx0 hbm.1 hbm.2 a b) ham.1 ham.2 (by
        unfold Gf at hr
        rcases hr with ⟨h1, h2⟩ | h2
        · exact Or.inl ⟨by norm_num at h1 ⊢; exact h1, h2⟩
        · exact Or.inr h2)
    intro q hq
    beta_reduce
    have ham' : (selP c x).qa ∈ Set.Icc (0:ℝ) 1 := ham
    rw [hD q hq, hD _ ⟨by linarith [ham'.1], by linarith [ham'.2]⟩]
    exact key q hq
  · have hfix' : br c (1 - x) (qaS c x) = qbS c x := hfix
    have hD : ∀ q ∈ Set.Icc (0:ℝ) 1, (∫ qa in (0 : ℝ)..1,
        (revBturfA x (bel (selP c x).qa qa) q ((selP c x).σA (bel (selP c x).qa qa) q) +
          revBturfB x (bel (selP c x).qa qa) q ((selP c x).σB (bel (selP c x).qa qa) q))) =
        Rf (1 - x) (qaS c x) q := by
      intro q hq
      rw [← intB_Rf]
      apply intervalIntegral.integral_congr
      intro t ht
      exact revB_sumN hx0 hx1 hNA hNB (bel_mem' ham.1 ham.2 ht) hq
    have hr := (br_spec (x := 1 - x) hc ham.1 ham.2).2
    rw [hfix'] at hr
    have key := thr_of_root (R := Rf (1 - x) (qaS c x)) (c := c) (h := qbS c x)
      (fun s1 s2 a b _ => Rf_mono (by linarith) ham.1 ham.2 a b) hbm.1 hbm.2 (by
        unfold Gf at hr
        rcases hr with ⟨h1, h2⟩ | h2
        · exact Or.inl ⟨by norm_num at h1 ⊢; exact h1, h2⟩
        · exact Or.inr h2)
    intro q hq
    beta_reduce
    have hbm' : (selP c x).qb ∈ Set.Icc (0:ℝ) 1 := hbm
    rw [hD q hq, hD _ ⟨by linarith [hbm'.1], by linarith [hbm'.2]⟩]
    exact key q hq

/-! ## continuity of the double belief integral in the parameters -/

/-- the inner integral `innerE` as an everywhere-defined function of `(x, β, u)`. -/
noncomputable def Jf (F : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.1 * F p.1 p.2.2 (p.2.1 / 2) - ∫ t in (1:ℝ)..p.2.1, F p.1 p.2.2 t

lemma Jf_cont {F : ℝ → ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    Continuous (Jf F) := by
  unfold Jf
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.2 (p.2.1 / 2) :=
    hF.comp (show Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.2, p.2.1 / 2) by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => ∫ t in (1:ℝ)..p.2.1, F p.1 p.2.2 t := by
    have hf : Continuous (Function.uncurry fun (p : ℝ × ℝ × ℝ) (t : ℝ) => F p.1 p.2.2 t) := by
      have : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => F q.1.1 q.1.2.2 q.2 :=
        hF.comp (show Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.2, q.2) by fun_prop)
      exact this
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 1) hf (s := fun p : ℝ × ℝ × ℝ => p.2.1) continuous_snd.fst
  exact (continuous_snd.fst.mul h1).sub h2

/-- the double belief integral as an everywhere-defined function of `(x, α, β)`. -/
noncomputable def Phf (F : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.1 * Jf F (p.1, p.2.2, p.2.1 / 2) - ∫ s in (1:ℝ)..p.2.1, Jf F (p.1, p.2.2, s)

lemma Phf_cont {F : ℝ → ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    Continuous (Phf F) := by
  unfold Phf
  have hJ := Jf_cont hF
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => Jf F (p.1, p.2.2, p.2.1 / 2) := hJ.comp (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => ∫ s in (1:ℝ)..p.2.1, Jf F (p.1, p.2.2, s) := by
    have hf : Continuous (Function.uncurry fun (p : ℝ × ℝ × ℝ) (s : ℝ) => Jf F (p.1, p.2.2, s)) := by
      have : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Jf F (q.1.1, q.1.2.2, q.2) :=
        hJ.comp (by fun_prop)
      exact this
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 1) hf (s := fun p : ℝ × ℝ × ℝ => p.2.1) continuous_snd.fst
  exact (continuous_snd.fst.mul h1).sub h2

lemma int2_eq_Phf {F : ℝ → ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    {x a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F x (bel a qa) (bel b qb) = Phf F (x, a, b) := by
  have hFx : Continuous (Function.uncurry (F x)) := by
    have : Continuous fun q : ℝ × ℝ => F x q.1 q.2 :=
      hF.comp (show Continuous fun q : ℝ × ℝ => (x, q.1, q.2) by fun_prop)
    exact this
  rw [int2_bel_eq ha0 ha1 hb0 hb1 (F x) hFx,
    int_bel_comp ha0 ha1 _ (innerE_cont b (F x) hFx)]
  have hJ : ∀ s, innerE b (F x) s = Jf F (x, b, s) := by
    intro s; unfold innerE Jf; simp only
    rw [intervalIntegral.integral_symm]; ring
  simp_rw [hJ]
  unfold Phf; simp only
  rw [intervalIntegral.integral_symm a 1]; ring

lemma int2_contOn {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) {S : Set ℝ} {a b : ℝ → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (haS : ∀ x ∈ S, a x ∈ Set.Icc (0:ℝ) 1)
    (hbS : ∀ x ∈ S, b x ∈ Set.Icc (0:ℝ) 1) :
    ContinuousOn (fun x => ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F x (bel (a x) qa) (bel (b x) qb))
      S := by
  have h1 : ContinuousOn (fun x => Phf F (x, a x, b x)) S :=
    (Phf_cont hF).comp_continuousOn (continuousOn_id.prodMk (ha.prodMk hb))
  refine h1.congr (fun x hx => ?_)
  exact int2_eq_Phf hF (haS x hx).1 (haS x hx).2 (hbS x hx).1 (hbS x hx).2

lemma contOn_max {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => max (f x) (g x)) s :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

lemma psi_contOn {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun x => lhs6 (selP c x) 0 x - rhs6 (selP c x) 0 x) (Set.Icc 0 1) := by
  have ha := qaS_cont hc
  have hb := qbS_cont hc
  have haS : ∀ x ∈ Set.Icc (0:ℝ) 1, qaS c x ∈ Set.Icc (0:ℝ) 1 := fun x hx => qaS_mem hc hx.1 hx.2
  have hbS : ∀ x ∈ Set.Icc (0:ℝ) 1, qbS c x ∈ Set.Icc (0:ℝ) 1 :=
    fun x hx => (qbS_spec hc hx.1 hx.2).1
  have E1 := int2_contOn (F := fun x u w => w - pn x (1 + u - w))
    (by have := pn_cont.comp (show Continuous fun p : ℝ × ℝ × ℝ => (p.1, 1 + p.2.1 - p.2.2) by
          fun_prop)
        exact continuous_snd.snd.sub this) ha hb haS hbS
  have E2 := int2_contOn (F := fun x u w => u - po x (1 + u - w))
    (by have := po_cont.comp (show Continuous fun p : ℝ × ℝ × ℝ => (p.1, 1 + p.2.1 - p.2.2) by
          fun_prop)
        exact continuous_snd.fst.sub this) ha hb haS hbS
  have E3 := int2_contOn (F := fun x u w => u - pn (1 - x) (1 + w - u))
    (by have := pn_cont.comp (show Continuous fun p : ℝ × ℝ × ℝ => (1 - p.1, 1 + p.2.2 - p.2.1) by
          fun_prop)
        exact continuous_snd.fst.sub this) ha hb haS hbS
  have E4 := int2_contOn (F := fun x u w => w - po (1 - x) (1 + w - u))
    (by have := po_cont.comp (show Continuous fun p : ℝ × ℝ × ℝ => (1 - p.1, 1 + p.2.2 - p.2.1) by
          fun_prop)
        exact continuous_snd.snd.sub this) ha hb haS hbS
  have E1' : ContinuousOn (fun x => ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1,
      (bel (qbS c x) qb - pn x (1 + bel (qaS c x) qa - bel (qbS c x) qb))) (Set.Icc 0 1) := E1
  have E2' : ContinuousOn (fun x => ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1,
      (bel (qaS c x) qa - po x (1 + bel (qaS c x) qa - bel (qbS c x) qb))) (Set.Icc 0 1) := E2
  have E3' : ContinuousOn (fun x => ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1,
      (bel (qaS c x) qa - pn (1 - x) (1 + bel (qbS c x) qb - bel (qaS c x) qa))) (Set.Icc 0 1) := E3
  have E4' : ContinuousOn (fun x => ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1,
      (bel (qbS c x) qb - po (1 - x) (1 + bel (qbS c x) qb - bel (qaS c x) qa))) (Set.Icc 0 1) := E4
  have c1 : ContinuousOn (fun x : ℝ => -x - 0) (Set.Icc 0 1) := by fun_prop
  have c2 : ContinuousOn (fun x : ℝ => -(1 - x)) (Set.Icc 0 1) := by fun_prop
  have c3 : ContinuousOn (fun x : ℝ => -x) (Set.Icc 0 1) := by fun_prop
  have c4 : ContinuousOn (fun x : ℝ => -(1 - x) - 0) (Set.Icc 0 1) := by fun_prop
  exact (c1.add (contOn_max (c2.add E1') (c3.add E2'))).sub
    (c4.add (contOn_max (c3.add E3') (c2.add E4')))

theorem selection_main (c : ℝ) (hc0 : 0 < c) :
    ∃ e : ℝ → BBDisclosure.Stage2.ProfileU,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsStage2EqU c x (e x)) ∧
      ContinuousOn (fun x => lhs6 (e x) 0 x - rhs6 (e x) 0 x) (Set.Ioo 0 1) :=
  ⟨selP c, fun x hx => selEq hc0 hx.1 hx.2, (psi_contOn hc0).mono Set.Ioo_subset_Icc_self⟩

end BBDLib

theorem solution (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) :
    ∃ e : ℝ → BBDisclosure.Stage2.ProfileU,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsStage2EqU c x (e x)) ∧
      ContinuousOn (fun x => lhs6 (e x) 0 x - rhs6 (e x) 0 x) (Set.Ioo 0 1) :=
  BBDLib.selection_main c hc0
