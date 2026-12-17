-- Prove2me | solution 1 for TeleDriving.AsymIntermediate.appD_case_ii_two_roots
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:43:07.502465+00:00
-- url     : https://prove2.me/submissions/942a280e-df4f-4bf1-a2a3-10a71a3fb6e8

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymIntermediate

lemma sign_pattern {D : Set ℝ} {G : ℝ → ℝ} (hG : StrictConcaveOn ℝ D G) {x y z : ℝ}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x < y) (gx : G x = 0) (gy : G y = 0) :
    0 < G z ↔ x < z ∧ z < y := by
  have key := hG.2
  rcases lt_trichotomy z x with h | h | h
  · have n1 : y - z ≠ 0 := by intro h'; linarith
    have := key hz hy (ne_of_lt (h.trans hxy)) (a := (y-x)/(y-z)) (b := (x-z)/(y-z))
      (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
    have e : ((y-x)/(y-z)) • z + ((x-z)/(y-z)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e, gy, gx] at this
    simp only [smul_eq_mul, mul_zero, add_zero] at this
    have hp : 0 < (y-x)/(y-z) := by apply div_pos <;> linarith
    constructor
    · intro hh; nlinarith [mul_pos hp hh]
    · intro hh; exact absurd hh.1 (not_lt.2 h.le)
  · subst h; simp [gx]
  · rcases lt_trichotomy z y with h2 | h2 | h2
    · have n1 : y - x ≠ 0 := by intro h'; linarith
      have := key hx hy (ne_of_lt hxy) (a := (y-z)/(y-x)) (b := (z-x)/(y-x))
        (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
      have e : ((y-z)/(y-x)) • x + ((z-x)/(y-x)) • y = z := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, gx, gy] at this
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      exact ⟨fun _ => ⟨h, h2⟩, fun _ => by simpa using this⟩
    · subst h2; simp [gy]
    · have n1 : z - x ≠ 0 := by intro h'; linarith
      have := key hx hz (ne_of_lt (hxy.trans h2)) (a := (z-y)/(z-x)) (b := (y-x)/(z-x))
        (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
      have e : ((z-y)/(z-x)) • x + ((y-x)/(z-x)) • z = y := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, gx, gy] at this
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      have hp : 0 < (y-x)/(z-x) := by apply div_pos <;> linarith
      constructor
      · intro hh; nlinarith [mul_pos hp hh]
      · intro hh; exact absurd hh.2 (not_lt.2 h2.le)

noncomputable def Gf (c a : ℝ) (w : ℝ) : ℝ := c - a - w ^ 2 - a / w

lemma Gf_sc (c a : ℝ) (ha : 0 ≤ a) : StrictConcaveOn ℝ (Set.Ioi 0) (Gf c a) := by
  have h1 : StrictConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => w ^ (2:ℤ)) :=
    strictConvexOn_zpow (by norm_num) (by norm_num)
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => a • w ^ (-1:ℤ)) :=
    (convexOn_zpow (-1)).smul ha
  have h3 := (h1.add_convexOn h2).neg
  have h4 := h3.add_const (c - a)
  have e : Gf c a = (-((fun w : ℝ => w ^ (2:ℤ)) + fun w : ℝ => a • w ^ (-1:ℤ)) + fun _ => c - a) := by
    funext w
    simp only [Gf, Pi.add_apply, Pi.neg_apply, smul_eq_mul, zpow_neg, zpow_one]
    rw [div_eq_mul_inv]; norm_num; ring
  rw [e]; exact h4


lemma rho_cmp (s lam : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (q : ℝ) (hq : 0 < q) (w : ℝ) (hw : 0 < w)
    (hw2 : w ^ 2 = (m : ℝ) + 1 - q) :
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔
        0 < Gf ((m : ℝ) + 1) (lam * s) w) ∧
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q = 1 ↔
        Gf ((m : ℝ) + 1) (lam * s) w = 0) := by
  have hsq : Real.sqrt ((m : ℝ) - q + 1) = w := by
    rw [show (m : ℝ) - q + 1 = w ^ 2 by linarith]
    exact Real.sqrt_sq hw.le
  have hr : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q
      = (lam * s + lam * s / w) / q := by
    unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
    rw [hsq]
    have : s / w + s ≠ 0 := by positivity
    field_simp
    ring
  have hG : Gf ((m : ℝ) + 1) (lam * s) w = q - (lam * s + lam * s / w) := by
    unfold Gf; linarith
  rw [hr, hG]
  constructor
  · rw [div_lt_one hq]; constructor <;> intro h <;> linarith
  · rw [div_eq_one_iff_eq hq.ne']; constructor <;> intro h <;> linarith

theorem main (s lam : ℝ) (hs : 0 < s) (hls : 2 ≤ lam * s) (m : ℕ)
    (hm1 : lam * s + 3 * (lam * s / 2) ^ ((2 : ℝ) / 3) - 1 < (m : ℝ))
    (hm2 : (m : ℝ) < 2 * lam * s) :
    ∃ q1 q2 : ℝ, lam * s ≤ q1 ∧ q1 < q2 ∧ q2 ≤ (m : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q1 = 1 ∧ TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q2 = 1 ∧
      ∀ q ∈ Set.Ioc (0 : ℝ) m, (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔ q1 < q ∧ q < q2) := by
  have hl : 0 < lam := by
    by_contra h; push_neg at h; nlinarith
  set a := lam * s with ha
  have ha2 : 2 ≤ a := hls
  have hm2' : (m : ℝ) < 2 * a := by rw [ha]; linarith
  set v : ℝ := (a / 2) ^ ((1 : ℝ) / 3) with hv
  have hv1 : 1 ≤ v := Real.one_le_rpow (by linarith) (by norm_num)
  have hv3 : v ^ 3 = a / 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hv2 : (a / 2) ^ ((2 : ℝ) / 3) = v ^ 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [hv2] at hm1
  have hvpos : 0 < v := by linarith
  have hGv : 0 < Gf ((m : ℝ) + 1) a v := by
    unfold Gf
    have : a / v = 2 * v ^ 2 := by
      rw [div_eq_iff hvpos.ne']; nlinarith
    rw [this]; nlinarith
  have hG1 : Gf ((m : ℝ) + 1) a 1 < 0 := by unfold Gf; norm_num; linarith
  have hpos : 0 < (m : ℝ) + 1 - a := by nlinarith
  set W : ℝ := Real.sqrt ((m : ℝ) + 1 - a) with hW
  have hWpos : 0 < W := Real.sqrt_pos.2 hpos
  have hW2 : W ^ 2 = (m : ℝ) + 1 - a := Real.sq_sqrt hpos.le
  have hvW : v < W := by
    rw [hW, Real.lt_sqrt hvpos.le]; nlinarith
  have hGW : Gf ((m : ℝ) + 1) a W < 0 := by
    unfold Gf; rw [hW2]; have : 0 < a / W := by positivity
    linarith
  have hcont : ContinuousOn (Gf ((m : ℝ) + 1) a) (Set.Ioi 0) := by
    unfold Gf
    apply ContinuousOn.sub
    · fun_prop
    · exact ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => ne_of_gt hx)
  obtain ⟨w1, hw1, hw1z⟩ := intermediate_value_Icc hv1
    (hcont.mono (fun x hx => lt_of_lt_of_le one_pos hx.1)) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hG1.le, hGv.le⟩)
  obtain ⟨w2, hw2, hw2z⟩ := intermediate_value_Icc' hvW.le
    (hcont.mono (fun x hx => lt_of_lt_of_le hvpos hx.1)) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hGW.le, hGv.le⟩)
  have h1v : w1 < v := lt_of_le_of_ne hw1.2 (by rintro rfl; linarith)
  have hv2' : v < w2 := lt_of_le_of_ne hw2.1 (by rintro rfl; linarith)
  have hw1p : 0 < w1 := by linarith [hw1.1]
  have hw2p : 0 < w2 := by linarith
  have hw1_1 : 1 ≤ w1 := hw1.1
  have hw2W : w2 ≤ W := hw2.2
  have hsc := Gf_sc ((m : ℝ) + 1) a (by linarith)
  have q1ge : a ≤ (m : ℝ) + 1 - w2 ^ 2 := by nlinarith
  refine ⟨(m : ℝ) + 1 - w2 ^ 2, (m : ℝ) + 1 - w1 ^ 2, q1ge, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · exact ((rho_cmp s lam m hs hl _ (by linarith) w2 hw2p (by ring)).2).2 hw2z
  · exact ((rho_cmp s lam m hs hl _ (by nlinarith) w1 hw1p (by ring)).2).2 hw1z
  · intro q hq
    have hqm : (q : ℝ) ≤ m := hq.2
    have hq0 : 0 < q := hq.1
    set w := Real.sqrt ((m : ℝ) + 1 - q) with hwdef
    have hwp : 0 < w := Real.sqrt_pos.2 (by linarith)
    have hw2' : w ^ 2 = (m : ℝ) + 1 - q := Real.sq_sqrt (by linarith)
    rw [(rho_cmp s lam m hs hl q hq0 w hwp hw2').1]
    rw [sign_pattern hsc (x := w1) (y := w2) (z := w) hw1p hw2p hwp (by linarith) hw1z hw2z]
    rw [← sq_lt_sq₀ hw1p.le hwp.le, ← sq_lt_sq₀ hwp.le hw2p.le, hw2']
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end TeleDriving.AsymIntermediate

theorem solution (s lam : ℝ) (hs : 0 < s) (hls : 2 ≤ lam * s) (m : ℕ)
    (hm1 : lam * s + 3 * (lam * s / 2) ^ ((2 : ℝ) / 3) - 1 < (m : ℝ))
    (hm2 : (m : ℝ) < 2 * lam * s) :
    ∃ q1 q2 : ℝ, lam * s ≤ q1 ∧ q1 < q2 ∧ q2 ≤ (m : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q1 = 1 ∧ TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q2 = 1 ∧
      ∀ q ∈ Set.Ioc (0 : ℝ) m, (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔ q1 < q ∧ q < q2) :=
  TeleDriving.AsymIntermediate.main s lam hs hls m hm1 hm2
