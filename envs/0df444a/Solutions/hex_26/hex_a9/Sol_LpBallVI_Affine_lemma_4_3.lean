-- Prove2me | solution 1 for LpBallVI.Affine.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:35:27.728499+00:00
-- url     : https://prove2.me/submissions/2b294e31-2acb-49ed-8465-dc4e88b1cde9

import Mathlib
import Definitions.hex_98.hex_16.Def_LpBallVI_Affine_Sigma

namespace LpBallVI.Affine.L43

open LpBallVI.Affine

lemma g_nonneg_eq {p : ℝ} (hp : 1 < p) {u : ℝ} (hu : 0 ≤ u) :
    |u| ^ (p - 2) * u = u ^ (p - 1) := by
  rcases hu.eq_or_lt with h | h
  · subst h
    rw [mul_zero, Real.zero_rpow (by linarith)]
  · rw [abs_of_pos h, ← Real.rpow_add_one h.ne']
    congr 1
    ring

lemma g_odd (p u : ℝ) : |(-u)| ^ (p - 2) * (-u) = -(|u| ^ (p - 2) * u) := by
  rw [abs_neg]; ring

lemma g_mono {p : ℝ} (hp : 1 < p) : Monotone (fun u : ℝ => |u| ^ (p - 2) * u) := by
  have key : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |s| ^ (p - 2) * s ≤ |t| ^ (p - 2) * t := by
    intro s t hs hst
    rw [g_nonneg_eq hp hs, g_nonneg_eq hp (hs.trans hst)]
    exact Real.rpow_le_rpow hs hst (by linarith)
  intro s t hst
  simp only
  rcases le_total 0 s with hs | hs
  · exact key hs hst
  rcases le_total 0 t with ht | ht
  · have h1 := key (le_refl 0) ht
    have h2 := key (le_refl 0) (neg_nonneg.mpr hs)
    rw [g_odd, mul_zero] at h2
    rw [mul_zero] at h1
    linarith
  · have h := key (neg_nonneg.mpr ht) (neg_le_neg hst)
    rw [g_odd, g_odd] at h
    linarith

variable {p lam : ℝ}

lemma h_sub (hp : 1 < p) (hlam : 0 < lam) {s t : ℝ} (hst : s ≤ t) :
    t - s ≤ hLam p lam t - hLam p lam s := by
  have := mul_le_mul_of_nonneg_left (g_mono hp hst) hlam.le
  simp only at this
  unfold hLam
  linarith

lemma h_strictMono (hp : 1 < p) (hlam : 0 < lam) : StrictMono (hLam p lam) := by
  intro s t hst
  have := h_sub hp hlam hst.le
  linarith

lemma h_odd (u : ℝ) : hLam p lam (-u) = -hLam p lam u := by
  unfold hLam; rw [g_odd]; ring

lemma h_pos_eq (hp : 1 < p) {u : ℝ} (hu : 0 ≤ u) : hLam p lam u = u + lam * u ^ (p - 1) := by
  unfold hLam; rw [g_nonneg_eq hp hu]

lemma h_zero : hLam p lam 0 = 0 := by
  unfold hLam; simp

lemma h_surj (hp : 1 < p) (hlam : 0 < lam) (t : ℝ) : ∃ u, hLam p lam u = t := by
  have pos : ∀ t, 0 ≤ t → ∃ u, hLam p lam u = t := by
    intro t ht
    have hc : ContinuousOn (hLam p lam) (Set.Icc 0 t) :=
      (continuous_id.add (continuous_const.mul
        (continuous_id.rpow_const (fun _ => Or.inr (by linarith))))).continuousOn.congr
        (fun u hu => h_pos_eq hp hu.1)
    have hmem : t ∈ Set.Icc (hLam p lam 0) (hLam p lam t) := by
      rw [h_zero, h_pos_eq hp ht]
      exact ⟨ht, by have := Real.rpow_nonneg ht (p - 1); nlinarith⟩
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc ht hc hmem
    exact ⟨u, hu⟩
  rcases le_total 0 t with ht | ht
  · exact pos t ht
  · obtain ⟨u, hu⟩ := pos (-t) (by linarith)
    exact ⟨-u, by rw [h_odd, hu, neg_neg]⟩

lemma sigma_eq (hp : 1 < p) (hlam : 0 < lam) {u t : ℝ} (hu : hLam p lam u = t) :
    sigmaLam p lam t = u := by
  unfold sigmaLam
  have : {v | hLam p lam v ≤ t} = Set.Iic u := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, ← hu, (h_strictMono hp hlam).le_iff_le]
  rw [this, csSup_Iic]

lemma h_sigma (hp : 1 < p) (hlam : 0 < lam) (t : ℝ) : hLam p lam (sigmaLam p lam t) = t := by
  obtain ⟨u, hu⟩ := h_surj hp hlam t
  rw [sigma_eq hp hlam hu, hu]

lemma sigma_mono (hp : 1 < p) (hlam : 0 < lam) : StrictMono (sigmaLam p lam) := by
  intro s t hst
  rw [← (h_strictMono hp hlam).lt_iff_lt, h_sigma hp hlam, h_sigma hp hlam]
  exact hst

lemma sigma_zero (hp : 1 < p) (hlam : 0 < lam) : sigmaLam p lam 0 = 0 :=
  sigma_eq hp hlam h_zero

lemma lip_aux (hp : 1 < p) (hlam : 0 < lam) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ sigmaLam p lam t - sigmaLam p lam s ∧ sigmaLam p lam t - sigmaLam p lam s ≤ t - s := by
  have hm : sigmaLam p lam s ≤ sigmaLam p lam t := (sigma_mono hp hlam).monotone hst
  have := h_sub hp hlam hm
  rw [h_sigma hp hlam, h_sigma hp hlam] at this
  exact ⟨by linarith, this⟩

lemma lip (hp : 1 < p) (hlam : 0 < lam) (s t : ℝ) :
    |sigmaLam p lam s - sigmaLam p lam t| ≤ |s - t| := by
  rcases le_total s t with hst | hst
  · obtain ⟨h1, h2⟩ := lip_aux hp hlam hst
    rw [abs_sub_comm s t, abs_of_nonneg (by linarith : 0 ≤ t - s), abs_le]
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := lip_aux hp hlam hst
    rw [abs_of_nonneg (by linarith : 0 ≤ s - t), abs_le]
    constructor <;> linarith

lemma sigma_pos (hp : 1 < p) (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) : 0 < sigmaLam p lam x := by
  have := sigma_mono hp hlam hx
  rwa [sigma_zero hp hlam] at this

lemma sigma_spec (hp : 1 < p) (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    x = sigmaLam p lam x + lam * sigmaLam p lam x ^ (p - 1) := by
  rw [← h_pos_eq hp (sigma_pos hp hlam hx).le, h_sigma hp hlam]

end LpBallVI.Affine.L43

open LpBallVI.Affine LpBallVI.Affine.L43 in
theorem solution (p lam : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (hlam : 0 < lam) :
    (∀ t, sigmaLam p lam (-t) = -sigmaLam p lam t) ∧
      StrictMono (sigmaLam p lam) ∧
      (∀ s t, |sigmaLam p lam s - sigmaLam p lam t| ≤ |s - t|) ∧
      (∀ t, |sigmaLam p lam t| ≤ |t|) ∧
      (p < 2 → StrictConvexOn ℝ (Set.Ioi 0) (sigmaLam p lam)) ∧
      (2 < p → StrictConcaveOn ℝ (Set.Ioi 0) (sigmaLam p lam)) := by
  have hm := h_strictMono hp hlam
  -- positivity and injectivity of σ for the convexity parts
  have setup : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≠ y →
      0 < sigmaLam p lam x ∧ 0 < sigmaLam p lam y ∧ sigmaLam p lam x ≠ sigmaLam p lam y := by
    intro x y hx hy hxy
    exact ⟨sigma_pos hp hlam hx, sigma_pos hp hlam hy, (sigma_mono hp hlam).injective.ne hxy⟩
  refine ⟨fun t => ?_, sigma_mono hp hlam, lip hp hlam, fun t => ?_, fun h2 => ?_, fun h2 => ?_⟩
  · exact sigma_eq hp hlam (by rw [h_odd, h_sigma hp hlam])
  · have := lip hp hlam t 0
    rwa [sigma_zero hp hlam, sub_zero, sub_zero] at this
  · refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    obtain ⟨hu, hv, huv⟩ := setup hx hy hxy
    set u := sigmaLam p lam x
    set v := sigmaLam p lam y
    have hc := (Real.strictConcaveOn_rpow (by linarith : (0:ℝ) < p - 1) (by linarith)).2
      (Set.mem_Ici.2 hu.le) (Set.mem_Ici.2 hv.le) huv ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    have hx' := sigma_spec hp hlam hx
    have hy' := sigma_spec hp hlam hy
    have hw : 0 ≤ a * u + b * v := by positivity
    rw [← hm.lt_iff_lt, h_sigma hp hlam, h_pos_eq hp hw]
    have := mul_lt_mul_of_pos_left hc hlam
    have e : a * x + b * y = (a * u + b * v) + lam * (a * u ^ (p - 1) + b * v ^ (p - 1)) := by
      rw [hx', hy']; ring
    linarith
  · refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    obtain ⟨hu, hv, huv⟩ := setup hx hy hxy
    set u := sigmaLam p lam x
    set v := sigmaLam p lam y
    have hc := (strictConvexOn_rpow (by linarith : (1:ℝ) < p - 1)).2
      (Set.mem_Ici.2 hu.le) (Set.mem_Ici.2 hv.le) huv ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    have hx' := sigma_spec hp hlam hx
    have hy' := sigma_spec hp hlam hy
    have hw : 0 ≤ a * u + b * v := by positivity
    rw [← hm.lt_iff_lt, h_sigma hp hlam, h_pos_eq hp hw]
    have := mul_lt_mul_of_pos_left hc hlam
    have e : a * x + b * y = (a * u + b * v) + lam * (a * u ^ (p - 1) + b * v ^ (p - 1)) := by
      rw [hx', hy']; ring
    linarith
