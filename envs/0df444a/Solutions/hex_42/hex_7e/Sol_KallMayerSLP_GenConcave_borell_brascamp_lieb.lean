-- Prove2me | solution 1 for KallMayerSLP.GenConcave.borell_brascamp_lieb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:35:55.711233+00:00
-- url     : https://prove2.me/submissions/b1c38cd0-1c4e-4e78-ba05-16346eecd935

import Mathlib
import Definitions.hex_39.hex_70.Def_KallMayerSLP_GenConcave_genMean
import Definitions.hex_06.hex_3d.Def_KallMayerSLP_GenConcave_concavityExponent
import Theorems.hex_43.hex_5d.Thm_ConvexOptimization_brunn_minkowski_real_line_weighted

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KallMayerSLP.GenConcave.BBLAux

theorem genMean_zero_left (γ : EReal) (lam b : ℝ) : genMean γ lam 0 b = 0 := by
  simp [genMean]

theorem genMean_zero_right (γ : EReal) (lam a : ℝ) : genMean γ lam a 0 = 0 := by
  simp [genMean]

theorem A_genMean_bot {lam a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genMean ⊥ lam a b = min a b := by
  simp [genMean, ha.ne', hb.ne']

theorem A_genMean_top {lam a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genMean ⊤ lam a b = max a b := by
  simp [genMean, ha.ne', hb.ne']

theorem A_genMean_zero {lam a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genMean ((0 : ℝ) : EReal) lam a b = a ^ lam * b ^ (1 - lam) := by
  simp [genMean, ha.ne', hb.ne']

theorem A_genMean_coe {x lam a b : ℝ} (hx : x ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    genMean (x : EReal) lam a b = (lam * a ^ x + (1 - lam) * b ^ x) ^ (1 / x) := by
  simp [genMean, ha.ne', hb.ne', hx]

theorem A_wsum_pos {lam X Y : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hX : 0 < X) (hY : 0 < Y) :
    0 < lam * X + (1 - lam) * Y := by
  obtain ⟨h0, h1⟩ := hlam
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [hY]
  · have : 0 ≤ (1 - lam) * Y := mul_nonneg (by linarith) hY.le
    have : 0 < lam * X := mul_pos h hX
    linarith

theorem genMean_nonneg (γ : EReal) {lam a b : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ genMean γ lam a b := by
  unfold genMean
  split_ifs
  · exact le_rfl
  · exact le_min ha hb
  · exact le_trans ha (le_max_left a b)
  · exact mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  · exact Real.rpow_nonneg (add_nonneg (mul_nonneg hlam.1 (Real.rpow_nonneg ha _))
      (mul_nonneg (by linarith [hlam.2]) (Real.rpow_nonneg hb _))) _

theorem A_mono_pos (γ : EReal) {lam a a' b b' : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (haa : a ≤ a') (hbb : b ≤ b') :
    genMean γ lam a b ≤ genMean γ lam a' b' := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb
  have hl0 := hlam.1
  have hl1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  induction γ using EReal.rec with
  | bot => rw [A_genMean_bot ha hb, A_genMean_bot ha' hb']; exact min_le_min haa hbb
  | top => rw [A_genMean_top ha hb, A_genMean_top ha' hb']; exact max_le_max haa hbb
  | coe x =>
    rcases eq_or_ne x 0 with hx | hx
    · subst hx
      rw [A_genMean_zero ha hb, A_genMean_zero ha' hb']
      exact mul_le_mul (Real.rpow_le_rpow ha.le haa hl0) (Real.rpow_le_rpow hb.le hbb hl1)
        (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ha'.le _)
    · rw [A_genMean_coe hx ha hb, A_genMean_coe hx ha' hb']
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have h1 : a' ^ x ≤ a ^ x := Real.rpow_le_rpow_of_nonpos ha haa hneg.le
        have h2 : b' ^ x ≤ b ^ x := Real.rpow_le_rpow_of_nonpos hb hbb hneg.le
        have hS' : 0 < lam * a' ^ x + (1 - lam) * b' ^ x :=
          A_wsum_pos hlam (Real.rpow_pos_of_pos ha' _) (Real.rpow_pos_of_pos hb' _)
        apply Real.rpow_le_rpow_of_nonpos hS'
        · nlinarith [mul_le_mul_of_nonneg_left h1 hl0, mul_le_mul_of_nonneg_left h2 hl1]
        · rw [one_div]; exact (inv_neg''.mpr hneg).le
      · have h1 : a ^ x ≤ a' ^ x := Real.rpow_le_rpow ha.le haa hpos.le
        have h2 : b ^ x ≤ b' ^ x := Real.rpow_le_rpow hb.le hbb hpos.le
        apply Real.rpow_le_rpow
        · exact add_nonneg (mul_nonneg hl0 (Real.rpow_nonneg ha.le _))
            (mul_nonneg hl1 (Real.rpow_nonneg hb.le _))
        · nlinarith [mul_le_mul_of_nonneg_left h1 hl0, mul_le_mul_of_nonneg_left h2 hl1]
        · positivity

theorem genMean_mono (γ : EReal) {lam a a' b b' : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haa : a ≤ a') (hbb : b ≤ b') :
    genMean γ lam a b ≤ genMean γ lam a' b' := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0; simp only [genMean, zero_mul, if_true]
    exact genMean_nonneg γ hlam haa (hb.trans hbb)
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst hb0; simp only [genMean, mul_zero, if_true]
    exact genMean_nonneg γ hlam (ha.trans haa) hbb
  exact A_mono_pos γ hlam ha0 hb0 haa hbb

theorem genMean_mul (γ : EReal) {lam t a b : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    genMean γ lam (t * a) (t * b) = t * genMean γ lam a b := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0; simp [genMean]
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst hb0; simp [genMean]
  have hta : 0 < t * a := mul_pos ht ha0
  have htb : 0 < t * b := mul_pos ht hb0
  have hl0 := hlam.1
  have hl1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  induction γ using EReal.rec with
  | bot => rw [A_genMean_bot hta htb, A_genMean_bot ha0 hb0, mul_min_of_nonneg _ _ ht.le]
  | top => rw [A_genMean_top hta htb, A_genMean_top ha0 hb0, mul_max_of_nonneg _ _ ht.le]
  | coe x =>
    rcases eq_or_ne x 0 with hx | hx
    · subst hx
      rw [A_genMean_zero hta htb, A_genMean_zero ha0 hb0,
        Real.mul_rpow ht.le ha0.le, Real.mul_rpow ht.le hb0.le]
      have : t ^ lam * t ^ (1 - lam) = t := by
        rw [← Real.rpow_add ht]; simp
      calc t ^ lam * a ^ lam * (t ^ (1 - lam) * b ^ (1 - lam))
          = (t ^ lam * t ^ (1 - lam)) * (a ^ lam * b ^ (1 - lam)) := by ring
        _ = _ := by rw [this]
    · rw [A_genMean_coe hx hta htb, A_genMean_coe hx ha0 hb0,
        Real.mul_rpow ht.le ha0.le, Real.mul_rpow ht.le hb0.le]
      have hS : 0 ≤ lam * a ^ x + (1 - lam) * b ^ x :=
        add_nonneg (mul_nonneg hl0 (Real.rpow_nonneg ha0.le _))
          (mul_nonneg hl1 (Real.rpow_nonneg hb0.le _))
      have : lam * (t ^ x * a ^ x) + (1 - lam) * (t ^ x * b ^ x)
          = t ^ x * (lam * a ^ x + (1 - lam) * b ^ x) := by ring
      rw [this, Real.mul_rpow (Real.rpow_nonneg ht.le _) hS, one_div,
        Real.rpow_rpow_inv ht.le hx]

theorem A_holder2 {w α β X1 X2 Y1 Y2 : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (hX1 : 0 < X1) (hX2 : 0 < X2) (hY1 : 0 < Y1) (hY2 : 0 < Y2) :
    w * (X1 ^ α * Y1 ^ β) + (1 - w) * (X2 ^ α * Y2 ^ β) ≤
      (w * X1 + (1 - w) * X2) ^ α * (w * Y1 + (1 - w) * Y2) ^ β := by
  set A := w * X1 + (1 - w) * X2 with hA
  set B := w * Y1 + (1 - w) * Y2 with hB
  have hA0 : 0 < A := A_wsum_pos hw hX1 hX2
  have hB0 : 0 < B := A_wsum_pos hw hY1 hY2
  have hw0 := hw.1
  have hw1 : 0 ≤ 1 - w := by linarith [hw.2]
  have key : ∀ X Y : ℝ, 0 < X → 0 < Y →
      X ^ α * Y ^ β ≤ A ^ α * B ^ β * (α * (X / A) + β * (Y / B)) := by
    intro X Y hX hY
    have e : X ^ α * Y ^ β = A ^ α * B ^ β * ((X / A) ^ α * (Y / B) ^ β) := by
      rw [Real.div_rpow hX.le hA0.le, Real.div_rpow hY.le hB0.le]
      have h1 : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hA0 _).ne'
      have h2 : B ^ β ≠ 0 := (Real.rpow_pos_of_pos hB0 _).ne'
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.geom_mean_le_arith_mean2_weighted hα hβ (by positivity) (by positivity) hαβ
  have k1 := mul_le_mul_of_nonneg_left (key X1 Y1 hX1 hY1) hw0
  have k2 := mul_le_mul_of_nonneg_left (key X2 Y2 hX2 hY2) hw1
  have hsum : w * (α * (X1 / A) + β * (Y1 / B)) + (1 - w) * (α * (X2 / A) + β * (Y2 / B)) = 1 := by
    have : w * (α * (X1 / A) + β * (Y1 / B)) + (1 - w) * (α * (X2 / A) + β * (Y2 / B))
        = α * (A / A) + β * (B / B) := by rw [hA, hB]; ring
    rw [this, div_self hA0.ne', div_self hB0.ne']; linarith
  calc w * (X1 ^ α * Y1 ^ β) + (1 - w) * (X2 ^ α * Y2 ^ β)
      ≤ w * (A ^ α * B ^ β * (α * (X1 / A) + β * (Y1 / B)))
        + (1 - w) * (A ^ α * B ^ β * (α * (X2 / A) + β * (Y2 / B))) := add_le_add k1 k2
    _ = A ^ α * B ^ β * (w * (α * (X1 / A) + β * (Y1 / B))
        + (1 - w) * (α * (X2 / A) + β * (Y2 / B))) := by ring
    _ = A ^ α * B ^ β := by rw [hsum, mul_one]

theorem A_holder_top {lam a b F G : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (hF : 0 < F) (hG : 0 < G) :
    lam * a + (1 - lam) * b ≤ max F G * (lam * (a / F) + (1 - lam) * (b / G)) := by
  have hl0 := hlam.1
  have hl1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  have h1 : a ≤ max F G * (a / F) := by
    rw [mul_div_assoc', le_div_iff₀ hF]; nlinarith [le_max_left F G]
  have h2 : b ≤ max F G * (b / G) := by
    rw [mul_div_assoc', le_div_iff₀ hG]; nlinarith [le_max_right F G]
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0, mul_le_mul_of_nonneg_left h2 hl1]

theorem A_holder_neg_one {lam a b F G : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (hF : 0 < F) (hG : 0 < G) :
    min a b ≤ (lam * F ^ (-1 : ℝ) + (1 - lam) * G ^ (-1 : ℝ)) ^ (1 / (-1 : ℝ)) *
      (lam * (a / F) + (1 - lam) * (b / G)) := by
  have hl0 := hlam.1
  have hl1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  rw [Real.rpow_neg_one, Real.rpow_neg_one, show (1 : ℝ) / (-1) = -1 by norm_num,
    Real.rpow_neg_one]
  have hD : 0 < lam * F⁻¹ + (1 - lam) * G⁻¹ :=
    A_wsum_pos hlam (inv_pos.mpr hF) (inv_pos.mpr hG)
  rw [le_inv_mul_iff₀ hD]
  have h1 : min a b * F⁻¹ ≤ a / F := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have h2 : min a b * G⁻¹ ≤ b / G := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0, mul_le_mul_of_nonneg_left h2 hl1]

theorem A_holder_zero {lam a b F G : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (hF : 0 < F) (hG : 0 < G) :
    a ^ lam * b ^ (1 - lam) ≤ F ^ lam * G ^ (1 - lam) * (lam * (a / F) + (1 - lam) * (b / G)) := by
  have hl0 := hlam.1
  have hl1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  have e : a ^ lam * b ^ (1 - lam) = F ^ lam * G ^ (1 - lam) * ((a / F) ^ lam * (b / G) ^ (1 - lam)) := by
    rw [Real.div_rpow ha.le hF.le, Real.div_rpow hb.le hG.le]
    have h1 : F ^ lam ≠ 0 := (Real.rpow_pos_of_pos hF _).ne'
    have h2 : G ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hG _).ne'
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.geom_mean_le_arith_mean2_weighted hl0 hl1 (by positivity) (by positivity) (by ring)

theorem A_split_pow {x c F : ℝ} (hx : -1 < x) (hc : 0 < c) (hF : 0 < F) :
    c ^ (x / (1 + x)) = (c / F) ^ (x / (1 + x)) * (F ^ x) ^ (1 - x / (1 + x)) := by
  have h1x : 1 + x ≠ 0 := by linarith
  rw [← Real.rpow_mul hF.le, Real.div_rpow hc.le hF.le]
  have : x * (1 - x / (1 + x)) = x / (1 + x) := by field_simp; ring
  rw [this]
  have : F ^ (x / (1 + x)) ≠ 0 := (Real.rpow_pos_of_pos hF _).ne'
  field_simp

theorem A_holder_pos {x lam a b F G : ℝ} (hx : 0 < x) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hF : 0 < F) (hG : 0 < G) :
    (lam * a ^ (x / (1 + x)) + (1 - lam) * b ^ (x / (1 + x))) ^ (1 / (x / (1 + x))) ≤
      (lam * F ^ x + (1 - lam) * G ^ x) ^ (1 / x) * (lam * (a / F) + (1 - lam) * (b / G)) := by
  have h1x : 0 < 1 + x := by linarith
  set s := x / (1 + x) with hs
  have hs0 : 0 < s := div_pos hx h1x
  have hs1 : s < 1 := by rw [hs, div_lt_one h1x]; linarith
  have hu : 0 < a / F := div_pos ha hF
  have hv : 0 < b / G := div_pos hb hG
  have hFx : 0 < F ^ x := Real.rpow_pos_of_pos hF _
  have hGx : 0 < G ^ x := Real.rpow_pos_of_pos hG _
  have hU : 0 < lam * (a / F) + (1 - lam) * (b / G) := A_wsum_pos hlam hu hv
  have hP : 0 < lam * F ^ x + (1 - lam) * G ^ x := A_wsum_pos hlam hFx hGx
  have hQ : lam * a ^ s + (1 - lam) * b ^ s ≤
      (lam * (a / F) + (1 - lam) * (b / G)) ^ s * (lam * F ^ x + (1 - lam) * G ^ x) ^ (1 - s) := by
    rw [A_split_pow (by linarith) ha hF, A_split_pow (by linarith) hb hG]
    exact A_holder2 hlam hs0.le (by linarith) (by ring) hu hv hFx hGx
  have hQ0 : 0 ≤ lam * a ^ s + (1 - lam) * b ^ s :=
    (A_wsum_pos hlam (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb s)).le
  calc (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 / s)
      ≤ ((lam * (a / F) + (1 - lam) * (b / G)) ^ s *
          (lam * F ^ x + (1 - lam) * G ^ x) ^ (1 - s)) ^ (1 / s) :=
        Real.rpow_le_rpow hQ0 hQ (by positivity)
    _ = (lam * (a / F) + (1 - lam) * (b / G)) ^ (s * (1 / s)) *
          (lam * F ^ x + (1 - lam) * G ^ x) ^ ((1 - s) * (1 / s)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hP.le _),
          ← Real.rpow_mul hU.le, ← Real.rpow_mul hP.le]
    _ = _ := by
        have e1 : s * (1 / s) = 1 := by field_simp
        have e2 : (1 - s) * (1 / s) = 1 / x := by rw [hs]; field_simp; ring
        rw [e1, e2, Real.rpow_one, mul_comm]

theorem A_holder_neg {x lam a b F G : ℝ} (hx1 : -1 < x) (hx : x < 0) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hF : 0 < F) (hG : 0 < G) :
    (lam * a ^ (x / (1 + x)) + (1 - lam) * b ^ (x / (1 + x))) ^ (1 / (x / (1 + x))) ≤
      (lam * F ^ x + (1 - lam) * G ^ x) ^ (1 / x) * (lam * (a / F) + (1 - lam) * (b / G)) := by
  have h1x : 0 < 1 + x := by linarith
  set s := x / (1 + x) with hs
  have hu : 0 < a / F := div_pos ha hF
  have hv : 0 < b / G := div_pos hb hG
  have hU : 0 < lam * (a / F) + (1 - lam) * (b / G) := A_wsum_pos hlam hu hv
  have hFx : 0 < F ^ x := Real.rpow_pos_of_pos hF _
  have hGx : 0 < G ^ x := Real.rpow_pos_of_pos hG _
  have hP : 0 < lam * F ^ x + (1 - lam) * G ^ x := A_wsum_pos hlam hFx hGx
  have has : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have hbs : 0 < b ^ s := Real.rpow_pos_of_pos hb _
  have hQ : 0 < lam * a ^ s + (1 - lam) * b ^ s := A_wsum_pos hlam has hbs
  have rep : ∀ c C : ℝ, 0 < c → 0 < C → C ^ x = (c ^ s) ^ (1 + x) * (c / C) ^ (-x) := by
    intro c C hc hC
    rw [← Real.rpow_mul hc.le, show s * (1 + x) = x by rw [hs]; field_simp,
      Real.div_rpow hc.le hC.le, Real.rpow_neg hC.le]
    have e : c ^ x * (c ^ (-x) / (C ^ x)⁻¹) = (c ^ x * c ^ (-x)) * C ^ x := by
      rw [div_inv_eq_mul]; ring
    rw [e, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul]
  have hPle : lam * F ^ x + (1 - lam) * G ^ x ≤
      (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 + x) * (lam * (a / F) + (1 - lam) * (b / G)) ^ (-x) := by
    rw [rep a F ha hF, rep b G hb hG]
    exact A_holder2 hlam h1x.le (by linarith) (by ring) has hbs hu hv
  have step : ((lam * a ^ s + (1 - lam) * b ^ s) ^ (1 + x) *
      (lam * (a / F) + (1 - lam) * (b / G)) ^ (-x)) ^ (1 / x) ≤
      (lam * F ^ x + (1 - lam) * G ^ x) ^ (1 / x) :=
    Real.rpow_le_rpow_of_nonpos hP hPle (by rw [one_div]; exact (inv_neg''.mpr hx).le)
  have e : ((lam * a ^ s + (1 - lam) * b ^ s) ^ (1 + x) *
      (lam * (a / F) + (1 - lam) * (b / G)) ^ (-x)) ^ (1 / x) =
      (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 / s) * (lam * (a / F) + (1 - lam) * (b / G)) ^ (-1 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hQ.le _) (Real.rpow_nonneg hU.le _),
      ← Real.rpow_mul hQ.le, ← Real.rpow_mul hU.le]
    have e1 : (1 + x) * (1 / x) = 1 / s := by rw [hs]; field_simp
    have e2 : -x * (1 / x) = -1 := by rw [neg_mul, mul_one_div, div_self hx.ne]
    rw [e1, e2]
  rw [e] at step
  have hUinv : (lam * (a / F) + (1 - lam) * (b / G)) ^ (-1 : ℝ) * (lam * (a / F) + (1 - lam) * (b / G)) = 1 := by
    rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ hU.ne'
  calc (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 / s)
      = (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 / s) *
          (lam * (a / F) + (1 - lam) * (b / G)) ^ (-1 : ℝ) * (lam * (a / F) + (1 - lam) * (b / G)) := by
        rw [mul_assoc, hUinv, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right step hU.le

theorem A_cE_coe (n : ℕ) (x : ℝ) : concavityExponent n (x : EReal) =
    if 1 + (n : ℝ) * x = 0 then ⊥ else ((x / (1 + (n : ℝ) * x) : ℝ) : EReal) := by
  unfold concavityExponent
  rw [if_neg (EReal.coe_ne_bot x), if_neg (EReal.coe_ne_top x), EReal.toReal_coe]

theorem A_cE_top (n : ℕ) : concavityExponent n ⊤ = ((1 / (n : ℝ) : ℝ) : EReal) := by
  simp [concavityExponent]

theorem genMean_holder (p : EReal) (hp : (-1 : EReal) ≤ p) {lam a b F G : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) (hF : 0 < F) (hG : 0 < G) :
    genMean (concavityExponent 1 p) lam a b ≤
      genMean p lam F G * (lam * (a / F) + (1 - lam) * (b / G)) := by
  induction p using EReal.rec with
  | bot => exfalso; simp at hp; exact EReal.coe_ne_top 1 hp
  | top =>
    rw [A_cE_top, A_genMean_top hF hG, A_genMean_coe (by norm_num) ha hb]
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    exact A_holder_top hlam ha hb hF hG
  | coe x =>
    have hx : -1 ≤ x := by
      have : ((-1 : ℝ) : EReal) ≤ (x : EReal) := by simpa using hp
      exact_mod_cast this
    rw [A_cE_coe]
    simp only [Nat.cast_one, one_mul]
    split_ifs with h
    · have hx1 : x = -1 := by linarith
      subst hx1
      rw [A_genMean_bot ha hb, A_genMean_coe (by norm_num) hF hG]
      exact A_holder_neg_one hlam ha hb hF hG
    · have hx1 : -1 < x := lt_of_le_of_ne hx (fun h' => h (by rw [← h']; ring))
      rcases lt_trichotomy x 0 with hneg | hzero | hpos
      · rw [A_genMean_coe (div_ne_zero hneg.ne (by linarith)) ha hb, A_genMean_coe hneg.ne hF hG]
        exact A_holder_neg hx1 hneg hlam ha hb hF hG
      · subst hzero
        simp only [zero_div]
        rw [A_genMean_zero ha hb, A_genMean_zero hF hG]
        exact A_holder_zero hlam ha hb hF hG
      · rw [A_genMean_coe (div_ne_zero hpos.ne' (by linarith)) ha hb, A_genMean_coe hpos.ne' hF hG]
        exact A_holder_pos hpos hlam ha hb hF hG

theorem genMean_tendsto (κ : EReal) {lam a b : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => genMean κ lam (u n) (v n)) atTop (𝓝 (genMean κ lam a b)) := by
  have hev : ∀ᶠ n in atTop, 0 < u n ∧ 0 < v n :=
    (hu.eventually (lt_mem_nhds ha)).and (hv.eventually (lt_mem_nhds hb))
  induction κ using EReal.rec with
  | bot =>
    rw [A_genMean_bot ha hb]
    exact (hu.min hv).congr' (hev.mono fun n hn => (A_genMean_bot hn.1 hn.2).symm)
  | top =>
    rw [A_genMean_top ha hb]
    exact (hu.max hv).congr' (hev.mono fun n hn => (A_genMean_top hn.1 hn.2).symm)
  | coe x =>
    rcases eq_or_ne x 0 with hx | hx
    · subst hx
      rw [A_genMean_zero ha hb]
      exact ((hu.rpow_const (Or.inl ha.ne')).mul (hv.rpow_const (Or.inl hb.ne'))).congr'
        (hev.mono fun n hn => (A_genMean_zero hn.1 hn.2).symm)
    · rw [A_genMean_coe hx ha hb]
      have hS : 0 < lam * a ^ x + (1 - lam) * b ^ x :=
        A_wsum_pos hlam (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
      exact (((tendsto_const_nhds.mul (hu.rpow_const (Or.inl ha.ne'))).add
        (tendsto_const_nhds.mul (hv.rpow_const (Or.inl hb.ne')))).rpow_const
          (Or.inl hS.ne')).congr' (hev.mono fun n hn => (A_genMean_coe hx hn.1 hn.2).symm)

theorem A_hp_real {n : ℕ} {x : ℝ}
    (hp : (((-1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤ (x : EReal)) :
    -1 ≤ ((n : ℝ) + 1) * x := by
  have h : (-1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ x := EReal.coe_le_coe_iff.mp hp
  push_cast at h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hn] at h
  linarith

theorem concavityExponent_succ {n : ℕ} (hn : 1 ≤ n) (p : EReal)
    (hp : (((-1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤ p) :
    concavityExponent (n + 1) p = concavityExponent 1 (concavityExponent n p) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction p using EReal.rec with
  | bot => exact absurd hp (by simp)
  | top =>
    rw [A_cE_top, A_cE_top, A_cE_coe]
    simp only [Nat.cast_one, one_mul]
    rw [if_neg (by positivity)]
    congr 1
    push_cast
    field_simp
  | coe x =>
    have hx := A_hp_real hp
    have h1 : 1 + (n : ℝ) * x ≠ 0 := by nlinarith
    have h1' : 0 < 1 + (n : ℝ) * x := by nlinarith
    rw [A_cE_coe, A_cE_coe n, if_neg h1, A_cE_coe]
    simp only [Nat.cast_one, one_mul]
    push_cast
    have key : 1 + x / (1 + (n : ℝ) * x) = (1 + ((n : ℝ) + 1) * x) / (1 + (n : ℝ) * x) := by
      rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
    rw [key]
    by_cases h2 : 1 + ((n : ℝ) + 1) * x = 0
    · rw [if_pos h2, if_pos (by rw [h2, zero_div])]
    · rw [if_neg h2, if_neg (div_ne_zero h2 h1)]
      congr 1
      rw [div_div_div_cancel_right₀ h1]

theorem concavityExponent_ge {n : ℕ} (hn : 1 ≤ n) (p : EReal)
    (hp : (((-1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤ p) :
    (-1 : EReal) ≤ concavityExponent n p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction p using EReal.rec with
  | bot => exact absurd hp (by simp)
  | top =>
    rw [A_cE_top]
    have : (-1 : ℝ) ≤ 1 / (n : ℝ) := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    have h := EReal.coe_le_coe_iff.mpr this
    simpa using h
  | coe x =>
    have hx := A_hp_real hp
    have h1' : 0 < 1 + (n : ℝ) * x := by nlinarith
    rw [A_cE_coe, if_neg h1'.ne']
    have : (-1 : ℝ) ≤ x / (1 + (n : ℝ) * x) := by
      rw [le_div_iff₀ h1']; linarith
    have h := EReal.coe_le_coe_iff.mpr this
    simpa using h

end KallMayerSLP.GenConcave.BBLAux

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace KallMayerSLP.GenConcave.BBLAux

def BBLAt {α : Type*} [MeasurableSpace α] [AddCommMonoid α] [Module ℝ α]
    (μ : Measure α) (p κ : EReal) : Prop :=
  ∀ lam ∈ Icc (0 : ℝ) 1, ∀ (f g : α → ℝ) (h : α → ℝ≥0∞),
    Measurable f → Measurable g → Measurable h →
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → Integrable f μ → Integrable g μ →
    (∀ x y, ENNReal.ofReal (genMean p lam (f x) (g y)) ≤ h (lam • x + (1 - lam) • y)) →
    ENNReal.ofReal (genMean κ lam (∫ x, f x ∂μ) (∫ x, g x ∂μ)) ≤ ∫⁻ x, h x ∂μ

theorem B_bm (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1) (A B S : Set ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hS : ∀ x ∈ A, ∀ y ∈ B, lam * x + (1 - lam) * y ∈ S) :
    ENNReal.ofReal lam * volume A + ENNReal.ofReal (1 - lam) * volume B ≤ volume S := by
  rcases eq_or_lt_of_le hlam.1 with h0 | h0
  · subst h0
    obtain ⟨x, hx⟩ := hAn
    simp only [ENNReal.ofReal_zero, zero_mul, sub_zero, ENNReal.ofReal_one, one_mul, zero_add]
    exact measure_mono (fun y hy => by simpa using hS x hx y hy)
  rcases eq_or_lt_of_le hlam.2 with h1 | h1
  · subst h1
    obtain ⟨y, hy⟩ := hBn
    simp only [ENNReal.ofReal_one, one_mul, sub_self, ENNReal.ofReal_zero, zero_mul, add_zero]
    exact measure_mono (fun x hx => by simpa using hS x hx y hy)
  have key := ConvexOptimization.brunn_minkowski_real_line_weighted (1 - lam) (by linarith)
    (by linarith) A B hA hB hAn hBn
  rw [sub_sub_cancel] at key
  refine key.trans (measure_mono ?_)
  rintro z ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
  simpa [smul_eq_mul] using hS x hx y hy

theorem B_level (p : EReal) (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1) (f g : ℝ → ℝ)
    (h : ℝ → ℝ≥0∞) (hfm : Measurable f) (hgm : Measurable g)
    (_hf0 : ∀ x, 0 ≤ f x) (_hg0 : ∀ x, 0 ≤ g x)
    (hfgh : ∀ x y, ENNReal.ofReal (genMean p lam (f x) (g y)) ≤ h (lam • x + (1 - lam) • y))
    (F G : ℝ) (hFpos : 0 < F) (hGpos : 0 < G) (hfF : ∀ x, f x ≤ F) (hgG : ∀ x, g x ≤ G)
    (hFsup : ∀ c < F, ∃ x, c < f x) (hGsup : ∀ c < G, ∃ x, c < g x)
    (M : ℝ) (hMdef : genMean p lam F G = M) (hM : 0 < M) (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal lam * volume {x | t < f x * M / F} +
        ENNReal.ofReal (1 - lam) * volume {y | t < g y * M / G} ≤
      volume {z | t ≤ (min (h z) (ENNReal.ofReal M)).toReal} := by
  by_cases hMt : t < M
  · have hcF : t / M * F < F := by
      have : t / M < 1 := (div_lt_one hM).2 hMt
      nlinarith
    have hcG : t / M * G < G := by
      have : t / M < 1 := (div_lt_one hM).2 hMt
      nlinarith
    have hiff : ∀ (u K : ℝ), 0 < K → (t < u * M / K ↔ t / M * K < u) := by
      intro u K hK
      rw [lt_div_iff₀ hK, div_mul_eq_mul_div, div_lt_iff₀ hM]
    obtain ⟨x0, hx0⟩ := hFsup _ hcF
    obtain ⟨y0, hy0⟩ := hGsup _ hcG
    apply B_bm lam hlam
    · exact measurableSet_lt measurable_const ((hfm.mul_const _).div_const _)
    · exact measurableSet_lt measurable_const ((hgm.mul_const _).div_const _)
    · exact ⟨x0, (hiff _ _ hFpos).2 hx0⟩
    · exact ⟨y0, (hiff _ _ hGpos).2 hy0⟩
    · intro x hx y hy
      have hx' := (hiff _ _ hFpos).1 hx
      have hy' := (hiff _ _ hGpos).1 hy
      have htM : 0 < t / M := div_pos ht hM
      have hmono := genMean_mono p hlam (by positivity) (by positivity) hx'.le hy'.le
      rw [genMean_mul p hlam htM hFpos.le hGpos.le, hMdef, div_mul_cancel₀ _ hM.ne'] at hmono
      have hle : ENNReal.ofReal t ≤ h (lam * x + (1 - lam) * y) := by
        have := hfgh x y
        simp only [smul_eq_mul] at this
        exact (ENNReal.ofReal_le_ofReal hmono).trans this
      have htM' : t ≤ M := hMt.le
      show t ≤ (min (h (lam * x + (1 - lam) * y)) (ENNReal.ofReal M)).toReal
      have hne : min (h (lam * x + (1 - lam) * y)) (ENNReal.ofReal M) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
      exact (ENNReal.ofReal_le_iff_le_toReal hne).1
        (le_min hle (ENNReal.ofReal_le_ofReal htM'))
  · push Not at hMt
    have e1 : {x | t < f x * M / F} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have : f x * M / F ≤ M := by
        rw [div_le_iff₀ hFpos]; nlinarith [hfF x]
      linarith
    have e2 : {y | t < g y * M / G} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have : g y * M / G ≤ M := by
        rw [div_le_iff₀ hGpos]; nlinarith [hgG y]
      linarith
    rw [e1, e2]
    simp

theorem bbl_real_bounded (p : EReal) (hp : (-1 : EReal) ≤ p) (lam : ℝ)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (f g : ℝ → ℝ) (h : ℝ → ℝ≥0∞)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfi : Integrable f) (hgi : Integrable g)
    (C : ℝ) (hfC : ∀ x, f x ≤ C) (hgC : ∀ x, g x ≤ C)
    (hfgh : ∀ x y, ENNReal.ofReal (genMean p lam (f x) (g y)) ≤ h (lam • x + (1 - lam) • y)) :
    ENNReal.ofReal (genMean (concavityExponent 1 p) lam (∫ x, f x) (∫ x, g x)) ≤
      ∫⁻ x, h x := by
  set a := ∫ x, f x with ha_def
  set b := ∫ x, g x with hb_def
  have ha0 : 0 ≤ a := integral_nonneg hf0
  have hb0 : 0 ≤ b := integral_nonneg hg0
  rcases eq_or_lt_of_le ha0 with ha | ha
  · rw [← ha, genMean_zero_left]; simp
  rcases eq_or_lt_of_le hb0 with hb | hb
  · rw [← hb, genMean_zero_right]; simp
  have hfbdd : BddAbove (range f) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hfC x⟩
  have hgbdd : BddAbove (range g) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hgC x⟩
  set F := ⨆ x, f x with hF_def
  set G := ⨆ x, g x with hG_def
  have hfF : ∀ x, f x ≤ F := fun x => le_ciSup hfbdd x
  have hgG : ∀ x, g x ≤ G := fun x => le_ciSup hgbdd x
  have hFpos : 0 < F := by
    by_contra hF
    push Not at hF
    have h0 : ∀ x, f x = 0 := fun x => le_antisymm ((hfF x).trans hF) (hf0 x)
    have : a = 0 := by simp [ha_def, h0]
    linarith
  have hGpos : 0 < G := by
    by_contra hG
    push Not at hG
    have h0 : ∀ x, g x = 0 := fun x => le_antisymm ((hgG x).trans hG) (hg0 x)
    have : b = 0 := by simp [hb_def, h0]
    linarith
  have hhold := genMean_holder p hp hlam ha hb hFpos hGpos
  set M := genMean p lam F G with hM_def
  have hw : 0 ≤ lam * (a / F) + (1 - lam) * (b / G) := by
    have := hlam.1; have := hlam.2
    have : 0 ≤ 1 - lam := by linarith
    positivity
  rcases le_or_gt M 0 with hM | hM
  · have : genMean (concavityExponent 1 p) lam a b ≤ 0 :=
      hhold.trans (mul_nonpos_of_nonpos_of_nonneg hM hw)
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le
  have hlev := B_level p lam hlam f g h hfm hgm hf0 hg0 hfgh F G hFpos hGpos hfF hgG
    (fun c hc => exists_lt_of_lt_ciSup hc) (fun c hc => exists_lt_of_lt_ciSup hc)
    M hM_def.symm hM

  have hφm : Measurable (fun x => f x * M / F) := (hfm.mul_const _).div_const _
  have hψm : Measurable (fun y => g y * M / G) := (hgm.mul_const _).div_const _
  have hφ0 : ∀ x, 0 ≤ f x * M / F := fun x => by have := hf0 x; positivity
  have hψ0 : ∀ y, 0 ≤ g y * M / G := fun y => by have := hg0 y; positivity
  have hHm : Measurable (fun z => (min (h z) (ENNReal.ofReal M)).toReal) :=
    (hhm.min measurable_const).ennreal_toReal
  have hA_anti : Measurable (fun t : ℝ => volume {x | t < f x * M / F}) := by
    apply Antitone.measurable
    intro s t hst
    exact measure_mono (fun x (hx : t < _) => (lt_of_le_of_lt hst hx : s < _))
  have hB_anti : Measurable (fun t : ℝ => volume {y | t < g y * M / G}) := by
    apply Antitone.measurable
    intro s t hst
    exact measure_mono (fun x (hx : t < _) => (lt_of_le_of_lt hst hx : s < _))
  have hintA : ∫⁻ x, ENNReal.ofReal (f x * M / F) = ENNReal.ofReal (a * M / F) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hfi.mul_const _).div_const _)
      (ae_of_all _ hφ0)]
    congr 1
    rw [integral_div, integral_mul_const]
  have hintB : ∫⁻ y, ENNReal.ofReal (g y * M / G) = ENNReal.ofReal (b * M / G) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hgi.mul_const _).div_const _)
      (ae_of_all _ hψ0)]
    congr 1
    rw [integral_div, integral_mul_const]
  have hlam0 := hlam.1
  have hlam1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  calc ENNReal.ofReal (genMean (concavityExponent 1 p) lam a b)
      ≤ ENNReal.ofReal (lam * (a * M / F) + (1 - lam) * (b * M / G)) := by
        apply ENNReal.ofReal_le_ofReal
        refine hhold.trans (le_of_eq ?_)
        ring
    _ = ENNReal.ofReal lam * (∫⁻ x, ENNReal.ofReal (f x * M / F)) +
          ENNReal.ofReal (1 - lam) * (∫⁻ y, ENNReal.ofReal (g y * M / G)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hlam0, ENNReal.ofReal_mul hlam1, ← hintA, ← hintB]
    _ = ENNReal.ofReal lam * (∫⁻ t in Ioi 0, volume {x | t < f x * M / F}) +
          ENNReal.ofReal (1 - lam) * (∫⁻ t in Ioi 0, volume {y | t < g y * M / G}) := by
        rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hφ0) hφm.aemeasurable,
          lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hψ0) hψm.aemeasurable]
    _ = ∫⁻ t in Ioi 0, (ENNReal.ofReal lam * volume {x | t < f x * M / F} +
          ENNReal.ofReal (1 - lam) * volume {y | t < g y * M / G}) := by
        rw [lintegral_add_left (hA_anti.const_mul _), lintegral_const_mul _ hA_anti,
          lintegral_const_mul _ hB_anti]
    _ ≤ ∫⁻ t in Ioi 0, volume {z | t ≤ (min (h z) (ENNReal.ofReal M)).toReal} :=
        setLIntegral_mono' measurableSet_Ioi (fun t ht => hlev t ht)
    _ = ∫⁻ z, ENNReal.ofReal ((min (h z) (ENNReal.ofReal M)).toReal) := by
        rw [lintegral_eq_lintegral_meas_le volume (ae_of_all _ (fun z => ENNReal.toReal_nonneg))
          hHm.aemeasurable]
    _ ≤ ∫⁻ z, h z := by
        apply lintegral_mono
        intro z
        dsimp only
        rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
        exact min_le_left _ _

theorem bbl_real (p : EReal) (hp : (-1 : EReal) ≤ p) :
    BBLAt (volume : Measure ℝ) p (concavityExponent 1 p) := by
  intro lam hlam f g h hfm hgm hhm hf0 hg0 hfi hgi hfgh
  set a := ∫ x, f x with ha_def
  set b := ∫ x, g x with hb_def
  have ha0 : 0 ≤ a := integral_nonneg hf0
  have hb0 : 0 ≤ b := integral_nonneg hg0
  rcases eq_or_lt_of_le ha0 with ha | ha
  · rw [← ha, genMean_zero_left]; simp
  rcases eq_or_lt_of_le hb0 with hb | hb
  · rw [← hb, genMean_zero_right]; simp
  by_cases hinf : ∫⁻ x, h x = ∞
  · rw [hinf]; exact le_top
  have hmin_int : ∀ (u : ℝ → ℝ), Measurable u → (∀ x, 0 ≤ u x) → Integrable u →
      ∀ N : ℕ, Integrable (fun x => min (u x) (N : ℝ)) := by
    intro u hum hu0 hui N
    refine hui.mono (hum.min measurable_const).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_min (hu0 x) (Nat.cast_nonneg N)),
      abs_of_nonneg (hu0 x)]
    exact min_le_left _ _
  have hbound : ∀ N : ℕ, genMean (concavityExponent 1 p) lam (∫ x, min (f x) (N : ℝ))
      (∫ x, min (g x) (N : ℝ)) ≤ (∫⁻ x, h x).toReal := by
    intro N
    have key := bbl_real_bounded p hp lam hlam (fun x => min (f x) (N : ℝ))
      (fun x => min (g x) (N : ℝ)) h (hfm.min measurable_const) (hgm.min measurable_const) hhm
      (fun x => le_min (hf0 x) (Nat.cast_nonneg N)) (fun x => le_min (hg0 x) (Nat.cast_nonneg N))
      (hmin_int f hfm hf0 hfi N) (hmin_int g hgm hg0 hgi N) N
      (fun x => min_le_right _ _) (fun x => min_le_right _ _)
      (fun x y => (ENNReal.ofReal_le_ofReal (genMean_mono p hlam
        (le_min (hf0 x) (Nat.cast_nonneg N)) (le_min (hg0 y) (Nat.cast_nonneg N))
        (min_le_left _ _) (min_le_left _ _))).trans (hfgh x y))
    exact (ENNReal.ofReal_le_iff_le_toReal hinf).1 key
  have hconv : ∀ (u : ℝ → ℝ), Measurable u → (∀ x, 0 ≤ u x) → Integrable u →
      Tendsto (fun N : ℕ => ∫ x, min (u x) (N : ℝ)) atTop (𝓝 (∫ x, u x)) := by
    intro u hum hu0 hui
    refine tendsto_integral_of_dominated_convergence u
      (fun N => (hum.min measurable_const).aestronglyMeasurable) hui
      (fun N => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hu0 x) (Nat.cast_nonneg N))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (u x)] with N hN
      exact (min_eq_left hN).symm
  have hlim := genMean_tendsto (concavityExponent 1 p) hlam ha hb (hconv f hfm hf0 hfi)
    (hconv g hgm hg0 hgi)
  exact (ENNReal.ofReal_le_iff_le_toReal hinf).2 (le_of_tendsto' hlim hbound)

end KallMayerSLP.GenConcave.BBLAux

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace KallMayerSLP.GenConcave.BBLAux

theorem C_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f (μ.prod ν)) :
    Measurable (fun x => (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν).toReal) ∧
    Integrable (fun x => (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν).toReal) μ ∧
    ∫ x, (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν).toReal ∂μ = ∫ z, f z ∂(μ.prod ν) := by
  have hm : Measurable (fun x => ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν) :=
    Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hfm)
  have hprod : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν ∂μ =
      ∫⁻ z, ENNReal.ofReal (f z) ∂(μ.prod ν) :=
    (lintegral_prod _ (ENNReal.measurable_ofReal.comp hfm).aemeasurable).symm
  have hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν ∂μ ≠ ∞ := by
    rw [hprod]; exact hfi.lintegral_lt_top.ne
  refine ⟨hm.ennreal_toReal, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin), hprod,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfi.aestronglyMeasurable]

theorem C_section_pt {β : Type*} [MeasurableSpace β] (ν : Measure β)
    (u : β → ℝ) (hum : Measurable u) (hu0 : ∀ y, 0 ≤ u y)
    (hfin : ∫⁻ y, ENNReal.ofReal (u y) ∂ν ≠ ∞) :
    Integrable u ν ∧ ∫ y, u y ∂ν = (∫⁻ y, ENNReal.ofReal (u y) ∂ν).toReal := by
  refine ⟨⟨hum.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hu0)]
    exact lt_top_iff_ne_top.2 hfin
  · exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0)
      hum.aestronglyMeasurable

theorem BBLAt.prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid α] [Module ℝ α] [AddCommMonoid β] [Module ℝ β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {p κ κ' : EReal}
    (hβ : BBLAt ν p κ) (hα : BBLAt μ κ κ') : BBLAt (μ.prod ν) p κ' := by
  intro lam hlam f g h hfm hgm hhm hf0 hg0 hfi hgi hfgh
  obtain ⟨hFm, hFi, hFint⟩ := C_section μ ν f hfm hf0 hfi
  obtain ⟨hGm, hGi, hGint⟩ := C_section μ ν g hgm hg0 hgi
  have hHm : Measurable (fun x => ∫⁻ y, h (x, y) ∂ν) := Measurable.lintegral_prod_right' hhm
  have key := hα lam hlam (fun x => (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν).toReal)
    (fun x => (∫⁻ y, ENNReal.ofReal (g (x, y)) ∂ν).toReal) (fun x => ∫⁻ y, h (x, y) ∂ν)
    hFm hGm hHm (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hFi hGi ?_
  · rw [hFint, hGint, ← lintegral_prod h hhm.aemeasurable] at key
    exact key
  · intro x₁ x₂
    by_cases h1 : ∫⁻ y, ENNReal.ofReal (f (x₁, y)) ∂ν = ∞
    · simp only [h1, ENNReal.toReal_top, genMean_zero_left, ENNReal.ofReal_zero]
      exact bot_le
    by_cases h2 : ∫⁻ y, ENNReal.ofReal (g (x₂, y)) ∂ν = ∞
    · simp only [h2, ENNReal.toReal_top, genMean_zero_right, ENNReal.ofReal_zero]
      exact bot_le
    obtain ⟨hi1, he1⟩ := C_section_pt ν (fun y => f (x₁, y)) (hfm.comp measurable_prodMk_left)
      (fun y => hf0 _) h1
    obtain ⟨hi2, he2⟩ := C_section_pt ν (fun y => g (x₂, y)) (hgm.comp measurable_prodMk_left)
      (fun y => hg0 _) h2
    have := hβ lam hlam (fun y => f (x₁, y)) (fun y => g (x₂, y))
      (fun y => h (lam • x₁ + (1 - lam) • x₂, y))
      (hfm.comp measurable_prodMk_left) (hgm.comp measurable_prodMk_left)
      (hhm.comp measurable_prodMk_left) (fun y => hf0 _) (fun y => hg0 _) hi1 hi2 (by
        intro y₁ y₂
        have := hfgh (x₁, y₁) (x₂, y₂)
        simpa [Prod.smul_mk, Prod.mk_add_mk] using this)
    rw [he1, he2] at this
    exact this

theorem BBLAt.linearEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid α] [Module ℝ α] [AddCommMonoid β] [Module ℝ β]
    (μ : Measure α) (ν : Measure β) {p κ : EReal}
    (e : α ≃ₗ[ℝ] β) (he : Measurable e) (he' : Measurable e.symm)
    (hmp : MeasurePreserving e μ ν) (hβ : BBLAt ν p κ) : BBLAt μ p κ := by
  intro lam hlam f g h hfm hgm hhm hf0 hg0 hfi hgi hfgh
  let E : α ≃ᵐ β := ⟨e.toEquiv, he, he'⟩
  have hE : MeasurePreserving E μ ν := hmp
  have hEs : ∀ b, E.symm b = e.symm b := fun _ => rfl
  have hfi' : Integrable (fun b => f (e.symm b)) ν := by
    rw [← hE.integrable_comp_emb E.measurableEmbedding]
    simpa [Function.comp_def, E] using hfi
  have hgi' : Integrable (fun b => g (e.symm b)) ν := by
    rw [← hE.integrable_comp_emb E.measurableEmbedding]
    simpa [Function.comp_def, E] using hgi
  have res := hβ lam hlam (fun b => f (e.symm b)) (fun b => g (e.symm b))
    (fun b => h (e.symm b)) (hfm.comp he') (hgm.comp he') (hhm.comp he')
    (fun _ => hf0 _) (fun _ => hg0 _) hfi' hgi' (by
      intro x y
      have := hfgh (e.symm x) (e.symm y)
      simpa [map_add, map_smul] using this)
  have i1 : ∫ b, f (e.symm b) ∂ν = ∫ a, f a ∂μ := by
    rw [← hE.integral_comp' (g := fun b => f (e.symm b))]
    simp [E]
  have i2 : ∫ b, g (e.symm b) ∂ν = ∫ a, g a ∂μ := by
    rw [← hE.integral_comp' (g := fun b => g (e.symm b))]
    simp [E]
  have i3 : ∫⁻ b, h (e.symm b) ∂ν = ∫⁻ a, h a ∂μ := by
    rw [← hE.lintegral_comp_emb E.measurableEmbedding (fun b => h (e.symm b))]
    simp [E]
  rw [i1, i2, i3] at res
  exact res

noncomputable def C_finSuccLinearEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toEquiv := (Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℝ) 0).symm
  map_add' f g := by ext <;> rfl
  map_smul' c f := by ext <;> rfl

theorem bbl_pi (n : ℕ) (hn : 1 ≤ n) (p : EReal)
    (hp : (((-1 : ℝ) / (n : ℝ) : ℝ) : EReal) ≤ p) :
    BBLAt (volume : Measure (Fin n → ℝ)) p (concavityExponent n p) := by
  induction n, hn using Nat.le_induction generalizing p with
  | base =>
    have hp1 : (-1 : EReal) ≤ p := by
      have : (((-1 : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : EReal) = -1 := by norm_num
      rwa [this] at hp
    apply BBLAt.linearEquiv volume volume (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
    · exact (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable
    · exact (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
    · exact volume_preserving_funUnique (Fin 1) ℝ
    · exact bbl_real p hp1
  | succ n hn ih =>
    have hp' : (((-1 : ℝ) / (n : ℝ) : ℝ) : EReal) ≤ p := by
      refine le_trans ?_ hp
      apply EReal.coe_le_coe_iff.2
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      push_cast
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply one_div_le_one_div_of_le hn'
      linarith
    have hprod : BBLAt ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) p
        (concavityExponent 1 (concavityExponent n p)) :=
      BBLAt.prod volume volume (ih p hp') (bbl_real _ (concavityExponent_ge hn p hp))
    rw [concavityExponent_succ hn p hp]
    apply BBLAt.linearEquiv volume ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (C_finSuccLinearEquiv n)
    · exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurable
    · exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
    · exact volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    · exact hprod

theorem C_minorant {r : ℕ} (f : (Fin r → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f) :
    ∃ f'' : (Fin r → ℝ) → ℝ, Measurable f'' ∧ (∀ x, 0 ≤ f'' x) ∧ (∀ x, f'' x ≤ f x) ∧
      Integrable f'' ∧ ∫ x, f'' x = ∫ x, f x := by
  set f' := hf.1.aemeasurable.mk f
  have hf' : Measurable f' := hf.1.aemeasurable.measurable_mk
  have hae : f =ᵐ[volume] f' := hf.1.aemeasurable.ae_eq_mk
  set N := toMeasurable volume {x | ¬ f x = f' x}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hae
  have hsub : {x | ¬ f x = f' x} ⊆ N := subset_toMeasurable _ _
  have heq : ∀ x, x ∉ N → f x = f' x := fun x hx => by
    by_contra h; exact hx (hsub h)
  have hae2 : (Nᶜ.indicator f') =ᵐ[volume] f := by
    have : ∀ᵐ x ∂volume, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with x hx
    simp [Set.indicator_of_mem (show x ∈ Nᶜ from hx), heq x hx]
  refine ⟨Nᶜ.indicator f', hf'.indicator hNm.compl, ?_, ?_, hf.congr hae2.symm,
    integral_congr_ae hae2⟩
  · intro x
    by_cases hx : x ∈ N
    · simp [Set.indicator_of_notMem (show x ∉ Nᶜ from fun h => h hx)]
    · simp [Set.indicator_of_mem (show x ∈ Nᶜ from hx), ← heq x hx, hf0 x]
  · intro x
    by_cases hx : x ∈ N
    · simp [Set.indicator_of_notMem (show x ∉ Nᶜ from fun h => h hx), hf0 x]
    · simp [Set.indicator_of_mem (show x ∈ Nᶜ from hx), ← heq x hx]

theorem bbl_milestone {r : ℕ} (hr : 0 < r) (γ : EReal)
    (hγ : (((-1 : ℝ) / r : ℝ) : EReal) ≤ γ) (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (f g h : (Fin r → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : Integrable f) (hg : Integrable g) (hh : AEMeasurable h)
    (hfgh : ∀ x y : Fin r → ℝ, genMean γ lam (f x) (g y) ≤ h (lam • x + (1 - lam) • y)) :
    ENNReal.ofReal (genMean (concavityExponent r γ) lam (∫ x, f x) (∫ x, g x)) ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  classical
  obtain ⟨f₁, hf₁m, hf₁0, hf₁le, hf₁i, hf₁int⟩ := C_minorant f hf0 hf
  obtain ⟨g₁, hg₁m, hg₁0, hg₁le, hg₁i, hg₁int⟩ := C_minorant g hg0 hg
  set h' := hh.mk h
  have hh' : Measurable h' := hh.measurable_mk
  have hae : h =ᵐ[volume] h' := hh.ae_eq_mk
  set N := toMeasurable volume {x | ¬ h x = h' x}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hae
  have hsub : {x | ¬ h x = h' x} ⊆ N := subset_toMeasurable _ _
  have heq : ∀ x, x ∉ N → h x = h' x := fun x hx => by
    by_contra hc; exact hx (hsub hc)
  let H : (Fin r → ℝ) → ℝ≥0∞ := fun x => if x ∈ N then ∞ else ENNReal.ofReal (h' x)
  have hHm : Measurable H := by
    refine Measurable.ite hNm measurable_const ?_
    exact ENNReal.measurable_ofReal.comp hh'
  have hHint : ∫⁻ x, H x = ∫⁻ x, ENNReal.ofReal (h x) := by
    apply lintegral_congr_ae
    have : ∀ᵐ x ∂volume, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with x hx
    simp [H, hx, heq x hx]
  have key := bbl_pi r hr γ hγ lam hlam f₁ g₁ H hf₁m hg₁m hHm hf₁0 hg₁0 hf₁i hg₁i (by
    intro x y
    by_cases hz : lam • x + (1 - lam) • y ∈ N
    · simp [H, hz]
    · simp only [H, hz, if_false]
      rw [← heq _ hz]
      exact ENNReal.ofReal_le_ofReal (le_trans
        (genMean_mono γ hlam (hf₁0 x) (hg₁0 y) (hf₁le x) (hg₁le y)) (hfgh x y)))
  rw [hf₁int, hg₁int, hHint] at key
  exact key

end KallMayerSLP.GenConcave.BBLAux

open MeasureTheory KallMayerSLP.GenConcave

theorem solution {r : ℕ} (hr : 0 < r) (γ : EReal)
    (hγ : (((-1 : ℝ) / r : ℝ) : EReal) ≤ γ) (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (f g h : (Fin r → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : Integrable f) (hg : Integrable g) (hh : AEMeasurable h)
    (hfgh : ∀ x y : Fin r → ℝ, genMean γ lam (f x) (g y) ≤ h (lam • x + (1 - lam) • y)) :
    ENNReal.ofReal (genMean (concavityExponent r γ) lam (∫ x, f x) (∫ x, g x)) ≤
      ∫⁻ x, ENNReal.ofReal (h x) :=
  KallMayerSLP.GenConcave.BBLAux.bbl_milestone hr γ hγ lam hlam f g h hf0 hg0 hh0 hf hg hh hfgh
