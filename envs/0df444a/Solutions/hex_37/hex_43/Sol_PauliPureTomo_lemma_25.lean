-- Prove2me | solution 1 for PauliPureTomo.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T23:53:19.901606+00:00
-- url     : https://prove2.me/submissions/a6e66aa0-0aa2-4069-b054-408fd0a524b5

import Mathlib
import Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn
open PauliPureTomo

namespace PaShape

lemma sqrtAux (C : ℝ) (hC : 0 ≤ C) (x y : ℝ) :
    Real.sqrt (C + x ^ 2) - Real.sqrt (C + y ^ 2) ≤ |x - y| := by
  apply sub_le_iff_le_add.mpr
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hcross : (x - y) * y ≤ |x - y| * Real.sqrt (C + y ^ 2) := by
    calc
      _ ≤ |(x - y) * y| := le_abs_self _
      _ = |x - y| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (le_add_of_nonneg_left hC))
        (abs_nonneg _)
  rw [add_sq, sq_abs, Real.sq_sqrt (by positivity)]
  linarith only [hcross]

lemma sqrtDiff (C : ℝ) (hC : 0 ≤ C) (x y : ℝ) :
    |Real.sqrt (C + x ^ 2) - Real.sqrt (C + y ^ 2)| ≤ |x - y| := by
  exact abs_sub_le_iff.mpr ⟨sqrtAux C hC x y, by rw [abs_sub_comm x y]; exact sqrtAux C hC y x⟩

end PaShape

lemma paLip (A B t₀ : ℝ) (hBA : B ≤ A) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    LipschitzWith 1 (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) := by
  have hform (t : ℝ) : A - B * Real.cos (t - t₀) =
      A - B + (Real.sqrt (2 * B) * Real.sin ((t - t₀) / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hc := Real.cos_two_mul_eq_one_sub ((t - t₀) / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hc
    rw [hc]
    ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, hform]
  apply (PaShape.sqrtDiff (A - B) (sub_nonneg.mpr hBA) _ _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb : Real.sqrt (2 * B) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  calc
    _ ≤ 2 * |(x - t₀) / 2 - (y - t₀) / 2| :=
      mul_le_mul hb (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _) (by norm_num)
    _ = |x - y| := by
      rw [show (x - t₀) / 2 - (y - t₀) / 2 = (x - y) / 2 by ring, abs_div,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      ring

namespace PaShape

lemma valley (g : ℝ → ℝ) (u w c : ℝ)
    (hw : 0 ≤ w) (hwπ : w ≤ Real.pi) (hu : u ≤ c) (hc : c ≤ u + Real.pi)
    (hg : ∀ x y : ℝ, |x - c| ≤ |y - c| → |y - c| ≤ Real.pi → g x ≤ g y) :
    IsValleyOn g (Set.Icc u (u + w)) := by
  have hbound (x : ℝ) (hx : x ∈ Set.Icc u (u + w)) : |x - c| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith only [hx.1, hc], by linarith only [hx.2, hu, hwπ]⟩
  refine ⟨min c (u + w), ⟨le_min hu (le_add_of_nonneg_right hw), min_le_right _ _⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    have hyc : y ≤ c := le_trans hy.2 (min_le_left _ _)
    apply hg y x _ (hbound x hx.1)
    rw [abs_of_nonpos (sub_nonpos.mpr hyc), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyc))]
    linarith only [hxy]
  · intro x hx y hy hxy
    rcases min_le_iff.mp (show min c (u + w) ≤ x from hx.2) with hcx | hend
    · apply hg x y _ (hbound y hy.1)
      rw [abs_of_nonneg (sub_nonneg.mpr hcx), abs_of_nonneg (sub_nonneg.mpr (hcx.trans hxy))]
      linarith only [hxy]
    · exact le_of_eq (congrArg g (le_antisymm hxy (hy.1.2.trans hend)))

lemma cosRadial (c x y : ℝ) (hxy : |x - c| ≤ |y - c|) (hy : |y - c| ≤ Real.pi) :
    Real.cos (y - c) ≤ Real.cos (x - c) := by
  rw [← Real.cos_abs, ← Real.cos_abs (x - c)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy hxy

end PaShape

lemma paTurn (A B t₀ : ℝ) (hB0 : 0 ≤ B) :
    ∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsSingleTurnOn (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) (Set.Icc u (u + w)) := by
  intro u w hw hwπ
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < 2 * Real.pi by positivity) (u - t₀) (-Real.pi)
  rw [zsmul_eq_mul] at hn
  let c := t₀ + n * (2 * Real.pi)
  have hcos (t : ℝ) : Real.cos (t - c) = Real.cos (t - t₀) := by
    dsimp [c]
    rw [← sub_sub, Real.cos_sub_int_mul_two_pi]
  rcases le_total u c with huc | hcu
  · left
    apply PaShape.valley _ u w c hw hwπ huc (by dsimp [c]; linarith only [hn.1])
    intro x y hxy hy
    have h := PaShape.cosRadial c x y hxy hy
    rw [hcos, hcos] at h
    exact Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left h hB0) A)
  · right
    apply PaShape.valley _ u w (c + Real.pi) hw hwπ
      (by dsimp [c]; linarith only [hn.2]) (by linarith only [hcu])
    intro x y hxy hy
    have h := PaShape.cosRadial (c + Real.pi) x y hxy hy
    rw [← sub_sub y c Real.pi, ← sub_sub x c Real.pi, Real.cos_sub_pi, Real.cos_sub_pi,
      hcos, hcos, neg_le_neg_iff] at h
    exact neg_le_neg (Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left h hB0) A))

namespace PaReg

open Real

private lemma bounds (d x : ℝ) (hd : 0 ≤ d) (hdπ : 2 * d ≤ π / 2)
    (hx : |x| ≤ 2 * d) :
    |sin x| ≤ 2 * sin d ∧ 0 ≤ 1 - cos x ∧ 1 - cos x ≤ 4 * (1 - cos d) := by
  have hπ := Real.pi_pos
  have hsd := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith)
  have hsin : sin (2 * d) ≤ 2 * sin d := by
    rw [Real.sin_two_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.cos_le_one d) (by positivity : 0 ≤ 2 * sin d)
  obtain ⟨hxm, hxp⟩ := abs_le.mp hx
  have hs₁ := Real.monotoneOn_sin (show x ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, by linarith⟩) (show 2 * d ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, hdπ⟩) hxp
  have hs₂ := Real.monotoneOn_sin (show -(2 * d) ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, by linarith⟩) (show x ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, by linarith⟩) hxm
  rw [Real.sin_neg] at hs₂
  refine ⟨abs_le.mpr ⟨by linarith, hs₁.trans hsin⟩, sub_nonneg.mpr (Real.cos_le_one x), ?_⟩
  have hc := Real.antitoneOn_cos (show |x| ∈ Set.Icc 0 π from
    ⟨abs_nonneg _, by linarith⟩) (show 2 * d ∈ Set.Icc 0 π from
    ⟨by linarith, by linarith⟩) hx
  rw [Real.cos_abs, Real.cos_two_mul] at hc
  nlinarith [sq_nonneg (1 - cos d)]

private lemma osc_aux (A U V d S : ℝ) (hd : 0 ≤ d) (hdπ : 2 * d ≤ π / 2)
    (f : ℝ → ℝ) (hf : ∀ t, f t = A + U * cos t + V * sin t)
    (h₁ : |f d - f 0| ≤ S) (h₂ : |f 0 - f (-d)| ≤ S) (h₃ : |f d - f (-d)| ≤ S)
    (x y : ℝ) (hx : |x| ≤ 2 * d) (hy : |y| ≤ 2 * d) :
    |f x - f y| ≤ 6 * S := by
  have hU : |U| * (1 - cos d) ≤ S := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one d)), ← abs_mul]
    refine abs_le.mpr ?_
    simp only [hf, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg, abs_le] at h₁ h₂
    constructor <;> linarith
  have hV : |V| * sin d ≤ S / 2 := by
    rw [← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hd
      (by linarith [Real.pi_pos])), ← abs_mul]
    refine abs_le.mpr ?_
    simp only [hf, Real.sin_neg, Real.cos_neg, abs_le] at h₃
    constructor <;> linarith
  obtain ⟨hsx, hcx, hcx'⟩ := bounds d x hd hdπ hx
  obtain ⟨hsy, hcy, hcy'⟩ := bounds d y hd hdπ hy
  have hC : |cos x - cos y| ≤ 4 * (1 - cos d) := by
    rw [abs_le]
    constructor <;> linarith
  have hS : |sin x - sin y| ≤ 4 * sin d := by
    rw [abs_le] at hsx hsy ⊢
    constructor <;> linarith
  rw [show f x - f y = U * (cos x - cos y) + V * (sin x - sin y) by
    rw [hf, hf]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hC (abs_nonneg U),
    mul_le_mul_of_nonneg_left hS (abs_nonneg V), hU, hV]

private lemma sample_sq {m M a b : ℝ} (hm : 0 ≤ m)
    (ha : m ≤ a ∧ a ≤ M) (hb : m ≤ b ∧ b ≤ M) :
    |a ^ 2 - b ^ 2| ≤ M ^ 2 - m ^ 2 := by
  have hM := hm.trans (ha.1.trans ha.2)
  rw [abs_sub_le_iff]
  exact ⟨sub_le_sub ((sq_le_sq₀ (hm.trans ha.1) hM).mpr ha.2)
           ((sq_le_sq₀ hm (hm.trans hb.1)).mpr hb.1),
    sub_le_sub ((sq_le_sq₀ (hm.trans hb.1) hM).mpr hb.2)
           ((sq_le_sq₀ hm (hm.trans ha.1)).mpr ha.1)⟩

private lemma osc_sqrt (A U V d : ℝ) (hd : 0 ≤ d) (hdπ : 2 * d ≤ π / 2)
    (f : ℝ → ℝ) (hn : ∀ t, 0 ≤ f t) (hf : ∀ t, f t ^ 2 = A + U * cos t + V * sin t)
    (x y : ℝ) (hx : |x| ≤ 2 * d) (hy : |y| ≤ 2 * d) :
    f x - f y ≤ 16 * (max (max (f (-d)) (f 0)) (f d) - min (min (f (-d)) (f 0)) (f d)) := by
  let m := min (min (f (-d)) (f 0)) (f d)
  let M := max (max (f (-d)) (f 0)) (f d)
  have hm : 0 ≤ m := le_min (le_min (hn _) (hn _)) (hn _)
  have h₁ : m ≤ f (-d) ∧ f (-d) ≤ M :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  have h₂ : m ≤ f 0 ∧ f 0 ≤ M :=
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  have h₃ : m ≤ f d ∧ f d ≤ M := ⟨min_le_right _ _, le_max_right _ _⟩
  have hD : 0 ≤ M - m := sub_nonneg.mpr (h₃.1.trans h₃.2)
  change f x - f y ≤ 16 * (M - m)
  by_cases he : f x ≤ f y
  · exact (sub_nonpos.mpr he).trans (by positivity)
  have hmax : ∃ z, |z| ≤ 2 * d ∧ M = f z := by
    rcases max_choice (max (f (-d)) (f 0)) (f d) with h | h
    · rcases max_choice (f (-d)) (f 0) with h' | h'
      · exact ⟨-d, by rw [abs_neg, abs_of_nonneg hd]; linarith, h.trans h'⟩
      · exact ⟨0, by rw [abs_zero]; linarith, h.trans h'⟩
    · exact ⟨d, by rw [abs_of_nonneg hd]; linarith, h⟩
  obtain ⟨z, hz, hxz, hMz⟩ : ∃ z, |z| ≤ 2 * d ∧ f x ≤ f z ∧ M ≤ f z := by
    rcases le_total M (f x) with h | h
    · exact ⟨x, hx, le_rfl, h⟩
    obtain ⟨z, hz, hM⟩ := hmax
    exact ⟨z, hz, h.trans hM.le, hM.le⟩
  have hyz := (lt_of_not_ge he).trans_le hxz
  have hzpos := (hn y).trans_lt hyz
  have hsq := osc_aux A U V d (M ^ 2 - m ^ 2) hd hdπ (fun t => f t ^ 2) hf
    (sample_sq hm h₃ h₂) (sample_sq hm h₂ h₁) (sample_sq hm h₃ h₁) z y hz hy
  apply le_of_mul_le_mul_right _ hzpos
  calc
    (f x - f y) * f z ≤ (f z - f y) * f z :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hxz _) hzpos.le
    _ ≤ f z ^ 2 - f y ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hyz.le) (hn y)]
    _ ≤ 6 * (M ^ 2 - m ^ 2) := (le_abs_self _).trans hsq
    _ ≤ 16 * (M - m) * f z := by
      have hsum : 6 * (M + m) ≤ 16 * f z := by linarith only [hD, hMz, hm]
      linarith only [mul_le_mul_of_nonneg_left hsum hD]

end PaReg

lemma paReg (A B t₀ : ℝ) (hBA : B ≤ A) (hB0 : 0 ≤ B) :
    ∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsRegularizedOn 16 (fun t => Real.sqrt (A - B * Real.cos (t - t₀)))
        (Set.Icc u (u + w)) := by
  intro u w _ hw v h hh hsub a ha b hb
  have hv := (hsub (show v ∈ Set.Icc v (v + h) from ⟨le_rfl, by linarith⟩)).1
  have hv' := (hsub (show v + h ∈ Set.Icc v (v + h) from ⟨by linarith, le_rfl⟩)).2
  let c := v + h / 2
  let g (t : ℝ) := Real.sqrt (A - B * Real.cos (t - t₀))
  have hg (t : ℝ) : g (c + t) ^ 2 =
      A + (-B * Real.cos (c - t₀)) * Real.cos t + (B * Real.sin (c - t₀)) * Real.sin t := by
    have hnonneg : 0 ≤ A - B * Real.cos (c + t - t₀) := by
      have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one (c + t - t₀)) hB0
      linarith
    unfold g
    rw [Real.sq_sqrt hnonneg, show c + t - t₀ = (c - t₀) + t by ring, Real.cos_add]
    ring
  have hdist (t : ℝ) (ht : t ∈ Set.Icc v (v + h)) : |t - c| ≤ 2 * (h / 4) := by
    dsimp [c]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ho := PaReg.osc_sqrt A (-B * Real.cos (c - t₀)) (B * Real.sin (c - t₀))
    (h / 4) (by linarith) (by linarith) (fun t => g (c + t))
    (fun _ => Real.sqrt_nonneg _) hg (a - c) (b - c) (hdist a ha) (hdist b hb)
  rw [add_sub_cancel, add_sub_cancel, add_zero, show c + -(h / 4) = v + h / 4 by
    unfold c; ring, show c + h / 4 = v + 3 * h / 4 by unfold c; ring] at ho
  exact ho

theorem solution (A B t₀ : ℝ) (hBA : B ≤ A) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    LipschitzWith 1 (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) ∧
    (∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsSingleTurnOn (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) (Set.Icc u (u + w))) ∧
    (∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsRegularizedOn 16 (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) (Set.Icc u (u + w))) := by
  exact ⟨paLip A B t₀ hBA hB0 hB1, paTurn A B t₀ hB0, paReg A B t₀ hBA hB0⟩

