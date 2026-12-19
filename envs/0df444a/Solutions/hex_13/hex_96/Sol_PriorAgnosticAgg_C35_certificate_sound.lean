-- Prove2me | solution 1 for PriorAgnosticAgg.C35.certificate_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:20:02.831918+00:00
-- url     : https://prove2.me/submissions/70433013-542e-4351-931d-3f14bfeed9ec

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_fb.hex_ad.Def_PriorAgnosticAgg_C35Chk

namespace PriorAgnosticAgg.C35R

open Real

noncomputable def α : ℝ := 323 / 625

lemma α_pos : 0 < α := by norm_num [α]
lemma α_lt1 : α < 1 := by norm_num [α]

/-- the log-odds aggregator at interior reports -/
noncomputable def Fr (q l : ℝ) : ℝ := 1 / (1 + ((1 - q) / q) ^ α * ((1 - l) / l) ^ α)

lemma odds_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < (1 - q) / q := div_pos (by linarith) h0

lemma Fr_eq (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 < l) (hl1 : l < 1) :
    Fr q l = 1 / (1 + ((1 - q) * (1 - l) / (q * l)) ^ α) := by
  unfold Fr
  rw [show (1 - q) * (1 - l) / (q * l) = ((1 - q) / q) * ((1 - l) / l) by field_simp]
  rw [Real.mul_rpow (odds_pos hq0 hq1).le (odds_pos hl0 hl1).le]

lemma Fr_pos (q l : ℝ) : 0 < q → q < 1 → 0 < l → l < 1 → 0 < Fr q l := by
  intro a b c d
  unfold Fr
  have := Real.rpow_nonneg (odds_pos a b).le α
  have := Real.rpow_nonneg (odds_pos c d).le α
  positivity

lemma Fr_lt1 (q l : ℝ) : 0 < q → q < 1 → 0 < l → l < 1 → Fr q l < 1 := by
  intro a b c d
  unfold Fr
  have h1 := Real.rpow_pos_of_pos (odds_pos a b) α
  have h2 := Real.rpow_pos_of_pos (odds_pos c d) α
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos h1 h2]

lemma odds_anti {q q' : ℝ} (h0 : 0 < q) (h : q ≤ q') : (1 - q') / q' ≤ (1 - q) / q := by
  have h0' : 0 < q' := lt_of_lt_of_le h0 h
  rw [div_le_div_iff₀ h0' h0]; nlinarith

lemma Fr_mono {q q' l l' : ℝ} (hq0 : 0 < q) (hq : q ≤ q') (hq1 : q' < 1) (hl0 : 0 < l) (hl : l ≤ l')
    (hl1 : l' < 1) : Fr q l ≤ Fr q' l' := by
  have hq0' : 0 < q' := lt_of_lt_of_le hq0 hq
  have hl0' : 0 < l' := lt_of_lt_of_le hl0 hl
  unfold Fr
  have a1 : ((1 - q') / q') ^ α ≤ ((1 - q) / q) ^ α :=
    Real.rpow_le_rpow (odds_pos hq0' hq1).le (odds_anti hq0 hq) α_pos.le
  have a2 : ((1 - l') / l') ^ α ≤ ((1 - l) / l) ^ α :=
    Real.rpow_le_rpow (odds_pos hl0' hl1).le (odds_anti hl0 hl) α_pos.le
  have b1 := Real.rpow_nonneg (odds_pos hq0' (by linarith)).le α
  have b2 := Real.rpow_nonneg (odds_pos hl0' hl1).le α
  apply one_div_le_one_div_of_le (by positivity)
  have := mul_le_mul a1 a2 b2 (Real.rpow_nonneg (odds_pos hq0 (by linarith)).le α)
  linarith

/-- derivative of `Fr` in `q` -/
lemma hasDerivAt_Fr_q (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 < l) (hl1 : l < 1) :
    HasDerivAt (fun x => Fr x l) (α * Fr q l * (1 - Fr q l) / (q * (1 - q))) q := by
  set h := ((1 - l) / l) ^ α with hh
  have hr : 0 < (1 - q) / q := odds_pos hq0 hq1
  have h0 : 0 ≤ h := Real.rpow_nonneg (odds_pos hl0 hl1).le α
  have hd1 : HasDerivAt (fun x => (1 - x) / x) (-1 / q ^ 2) q := by
    have := ((hasDerivAt_id q).const_sub 1).div (hasDerivAt_id q) hq0.ne'
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hd2 := hd1.rpow_const (p := α) (Or.inl hr.ne')
  have hpos : 0 < 1 + ((1 - q) / q) ^ α * h := by
    have := Real.rpow_nonneg hr.le α
    positivity
  have hd3 := (hasDerivAt_const q (1:ℝ)).div ((hd2.mul_const h).const_add 1) hpos.ne'
  show HasDerivAt (fun x => 1 / (1 + ((1 - x) / x) ^ α * h)) _ q
  refine hd3.congr_deriv ?_
  have hg : ((1 - q) / q) ^ (α - 1) = ((1 - q) / q) ^ α / ((1 - q) / q) := Real.rpow_sub_one hr.ne' α
  rw [hg]
  unfold Fr
  rw [← hh]
  have hq1' : (1 - q) ≠ 0 := by linarith
  field_simp
  ring

/-- derivative of `Fr` in `l` -/
lemma hasDerivAt_Fr_l (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 < l) (hl1 : l < 1) :
    HasDerivAt (fun x => Fr q x) (α * Fr q l * (1 - Fr q l) / (l * (1 - l))) l := by
  have e : (fun x => Fr q x) = (fun x => Fr x q) := by
    funext x; unfold Fr; rw [mul_comm]
  rw [e, show Fr q l = Fr l q by unfold Fr; rw [mul_comm]]
  exact hasDerivAt_Fr_q l q hl0 hl1 hq0 hq1

end PriorAgnosticAgg.C35R


namespace PriorAgnosticAgg.C35
open PriorAgnosticAgg.C35R Set

/-! ### rpow brackets -/

lemma rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (_hX : 0 ≤ X) (h : x ^ 625 ≤ X) :
    x ≤ X ^ ((625:ℕ)⁻¹ : ℝ) := by
  have e : x = (x ^ 625) ^ ((625:ℕ)⁻¹ : ℝ) := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
  rw [e]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

lemma rpow_le_of_le_pow {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (h : X ≤ x ^ 625) :
    X ^ ((625:ℕ)⁻¹ : ℝ) ≤ x := by
  have e : x = (x ^ 625) ^ ((625:ℕ)⁻¹ : ℝ) := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
  conv_rhs => rw [e]
  exact Real.rpow_le_rpow hX h (by positivity)

lemma rpow_α_eq {r : ℝ} (hr : 0 ≤ r) : r ^ α = (r ^ 323) ^ ((625:ℕ)⁻¹ : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num [α]

lemma rat_cast_eq (ρ : ℚ) (h : 0 < ρ) : (ρ : ℝ) = (ρ.num.toNat : ℝ) / (ρ.den : ℝ) := by
  have hn : 0 ≤ ρ.num := (Rat.num_pos.mpr h).le
  have e : (ρ.num : ℝ) = ((ρ.num.toNat : ℕ) : ℝ) := by
    have := Int.toNat_of_nonneg hn
    exact_mod_cast this.symm
  rw [Rat.cast_def, e]

lemma TW_cast : ((TW : ℕ) : ℝ) = ((2:ℝ) ^ 40) ^ eb := by
  rw [TW, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]; rfl

lemma rok_sound (ρ : ℚ) (hρ : 0 < ρ) (y : ℕ) (h : rok ρ y = true) :
    (y : ℝ) / 2 ^ 40 ≤ (ρ : ℝ) ^ α ∧ (ρ : ℝ) ^ α ≤ ((y : ℝ) + 1) / 2 ^ 40 := by
  simp only [rok, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := of_decide_eq_true h1
  have h2' := of_decide_eq_true h2
  have hD : (0:ℝ) < (ρ.den : ℝ) := by exact_mod_cast ρ.den_pos
  have r1 : (y:ℝ) ^ eb * (ρ.den : ℝ) ^ ea ≤ ((TW:ℕ):ℝ) * (ρ.num.toNat : ℝ) ^ ea := by
    exact_mod_cast h1'
  have r2 : ((TW:ℕ):ℝ) * (ρ.num.toNat : ℝ) ^ ea < ((y:ℝ) + 1) ^ eb * (ρ.den : ℝ) ^ ea := by
    exact_mod_cast h2'
  rw [TW_cast] at r1 r2
  simp only [ea, eb] at r1 r2
  have hr0 : (0:ℝ) ≤ ρ := by exact_mod_cast hρ.le
  have e323 : (ρ : ℝ) ^ 323 = (ρ.num.toNat : ℝ) ^ 323 / (ρ.den : ℝ) ^ 323 := by
    rw [rat_cast_eq ρ hρ, div_pow]
  have hDp : (0:ℝ) < (ρ.den : ℝ) ^ 323 := by positivity
  have hT : (0:ℝ) < ((2:ℝ) ^ 40) ^ 625 := by positivity
  rw [rpow_α_eq hr0]
  constructor
  · apply rpow_of_pow_le (by positivity) (by positivity)
    rw [div_pow, e323, div_le_div_iff₀ hT hDp]
    clear r2
    generalize ((2:ℝ) ^ 40) ^ 625 = T at r1 ⊢
    rw [mul_comm _ T]; exact r1
  · apply rpow_le_of_le_pow (by positivity) (by positivity)
    rw [div_pow, e323, div_le_div_iff₀ hDp hT]
    clear r1
    generalize ((2:ℝ) ^ 40) ^ 625 = T at r2 ⊢
    rw [mul_comm _ T]; exact r2.le

lemma rho_pos {q l : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 < l) (hl1 : l < 1) : 0 < rho q l := by
  unfold rho; apply div_pos <;> nlinarith

lemma F_bracket {q l : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 < l) (hl1 : l < 1) (y : ℕ)
    (h : rok (rho q l) y = true) : ((flo y : ℚ) : ℝ) ≤ Fr q l ∧ Fr q l ≤ ((fhi y : ℚ) : ℝ) := by
  have hq0' : (0:ℝ) < q := by exact_mod_cast hq0
  have hq1' : (q:ℝ) < 1 := by exact_mod_cast hq1
  have hl0' : (0:ℝ) < l := by exact_mod_cast hl0
  have hl1' : (l:ℝ) < 1 := by exact_mod_cast hl1
  obtain ⟨b1, b2⟩ := rok_sound _ (rho_pos hq0 hq1 hl0 hl1) y h
  have er : ((rho q l : ℚ) : ℝ) = (1 - q) * (1 - l) / (q * l) := by unfold rho; push_cast; ring
  rw [er] at b1 b2
  rw [Fr_eq _ _ hq0' hq1' hl0' hl1']
  have hpos : (0:ℝ) ≤ ((1 - q) * (1 - l) / (q * l) : ℝ) ^ α := Real.rpow_nonneg (by
    apply div_nonneg <;> nlinarith) _
  unfold flo fhi KK
  push_cast
  constructor
  · apply one_div_le_one_div_of_le (by positivity); linarith
  · apply one_div_le_one_div_of_le (by positivity)
    have : (0:ℝ) ≤ (y:ℝ) / 2 ^ 40 := by positivity
    linarith

/-! ### interval lemmas -/

lemma mul_le_max4 {x y a b c d : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx1 hy).trans (le_max_left _ _)
  have h2 : a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 ha).trans (le_max_left _ _)
  have h3 : b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with hb | hb
    · exact (mul_le_mul_of_nonneg_left hy2 hb).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 hb).trans (le_max_left _ _)
  rcases le_total (a * y) (b * y) with h | h
  · rw [max_eq_right h] at h1; exact h1.trans (h3.trans (le_max_right _ _))
  · rw [max_eq_left h] at h1; exact h1.trans (h2.trans (le_max_left _ _))

lemma min4_le_mul {x y a b c d : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  have h1 : min (a * y) (b * y) ≤ x * y := by
    rcases le_total 0 y with hy | hy
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hy)
  have h2 : min (a * c) (a * d) ≤ a * y := by
    rcases le_total 0 a with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha)
  have h3 : min (b * c) (b * d) ≤ b * y := by
    rcases le_total 0 b with hb | hb
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hb)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hb)
  rcases le_total (a * y) (b * y) with h | h
  · rw [min_eq_left h] at h1; exact ((min_le_left _ _).trans h2).trans h1
  · rw [min_eq_right h] at h1; exact ((min_le_right _ _).trans h3).trans h1

lemma qmax_cast (a b c d : ℚ) : ((qmax a b c d : ℚ) : ℝ) = max (max (a:ℝ) b) (max (c:ℝ) d) := by
  unfold qmax; push_cast; rfl
lemma qmin_cast (a b c d : ℚ) : ((qmin a b c d : ℚ) : ℝ) = min (min (a:ℝ) b) (min (c:ℝ) d) := by
  unfold qmin; push_cast; rfl

lemma mul_le_qmax {x y : ℝ} {a b c d : ℚ} (hx1 : (a:ℝ) ≤ x) (hx2 : x ≤ b) (hy1 : (c:ℝ) ≤ y)
    (hy2 : y ≤ d) : x * y ≤ ((qmax (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) := by
  rw [qmax_cast]; push_cast; exact mul_le_max4 hx1 hx2 hy1 hy2

lemma qmin_le_mul {x y : ℝ} {a b c d : ℚ} (hx1 : (a:ℝ) ≤ x) (hx2 : x ≤ b) (hy1 : (c:ℝ) ≤ y)
    (hy2 : y ≤ d) : ((qmin (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) ≤ x * y := by
  rw [qmin_cast]; push_cast; exact min4_le_mul hx1 hx2 hy1 hy2

lemma hlo_le {a b : ℚ} {x : ℝ} (ha : (a:ℝ) ≤ x) (hb : x ≤ b) : ((hlo a b : ℚ) : ℝ) ≤ x * (1 - x) := by
  unfold hlo; push_cast
  rcases le_total (x + a) 1 with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

lemma le_hhi {a b : ℚ} {x : ℝ} (ha : (a:ℝ) ≤ x) (hb : x ≤ b) : x * (1 - x) ≤ ((hhi a b : ℚ) : ℝ) := by
  unfold hhi
  split_ifs with hc
  · push_cast; nlinarith [sq_nonneg (x - 1/2)]
  · push_cast
    by_cases h1 : a ≤ 1 / 2
    · have h2 : b < 1 / 2 := by
        by_contra h3; exact hc ⟨h1, not_lt.mp h3⟩
      have h2' : ((b:ℚ):ℝ) < ((1/2:ℚ):ℝ) := Rat.cast_lt.mpr h2
      rw [show ((1/2:ℚ):ℝ) = 1/2 by norm_num] at h2'
      exact (by nlinarith : x * (1 - x) ≤ (b:ℝ) * (1 - b)).trans (le_max_right _ _)
    · have h1' : ((1/2:ℚ):ℝ) < ((a:ℚ):ℝ) := Rat.cast_lt.mpr (not_le.mp h1)
      rw [show ((1/2:ℚ):ℝ) = 1/2 by norm_num] at h1'
      exact (by nlinarith : x * (1 - x) ≤ (a:ℝ) * (1 - a)).trans (le_max_left _ _)

lemma sq_le_max {x t a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) : (x - t) ^ 2 ≤ max ((a - t) ^ 2) ((b - t) ^ 2) := by
  rcases le_total x t with h | h
  · exact (by nlinarith : (x - t) ^ 2 ≤ (a - t) ^ 2).trans (le_max_left _ _)
  · exact (by nlinarith : (x - t) ^ 2 ≤ (b - t) ^ 2).trans (le_max_right _ _)

lemma div_bounds {u v u0 u1 v0 v1 : ℝ} (hu0 : 0 ≤ u0) (h1 : u0 ≤ u) (h2 : u ≤ u1) (hv0 : 0 < v0)
    (h3 : v0 ≤ v) (h4 : v ≤ v1) : u0 / v1 ≤ u / v ∧ u / v ≤ u1 / v0 := by
  have hv : 0 < v := lt_of_lt_of_le hv0 h3
  have hv1 : 0 < v1 := lt_of_lt_of_le hv h4
  constructor
  · rw [div_le_div_iff₀ hv1 hv]; nlinarith
  · rw [div_le_div_iff₀ hv hv0]; nlinarith

/-! ### mean value step -/

lemma mv_step {f f' : ℝ → ℝ} {a b G : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hG : ∀ x ∈ Icc a b, |f' x| ≤ G) {x c : ℝ} (hx : x ∈ Icc a b) (hc : c ∈ Icc a b) :
    f x - f c ≤ G * |x - c| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hf z hz).hasDerivWithinAt) (fun z hz => by rw [Real.norm_eq_abs]; exact hG z hz)
    (convex_Icc a b) hc hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-! ### the aggregator on the box -/

noncomputable def FA (q l : ℝ) : ℝ := PriorAgnosticAgg.fAlpha 0.5168 q l

lemma FA_eq_Fr {q l : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 < l) (hl1 : l < 1) : FA q l = Fr q l := by
  unfold FA PriorAgnosticAgg.fAlpha Fr
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_neg (by rintro (h | h) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith)]
  norm_num [α]

lemma FA_zero {l : ℝ} (hl1 : l < 1) : FA 0 l = 0 := by
  unfold FA PriorAgnosticAgg.fAlpha
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_pos (Or.inl le_rfl)]

lemma FA_one {l : ℝ} (hl0 : 0 < l) : FA 1 l = 1 := by
  unfold FA PriorAgnosticAgg.fAlpha
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_neg (by rintro (h | h) <;> linarith),
    if_pos (Or.inl le_rfl)]

lemma flo_pos (y : ℕ) : (0:ℝ) < ((flo y : ℚ) : ℝ) := by unfold flo KK; push_cast; positivity
lemma flo_le1 (y : ℕ) : ((flo y : ℚ) : ℝ) ≤ 1 := by
  unfold flo KK; push_cast
  rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ ((y:ℝ) + 1) / 2 ^ 40 := by positivity
  linarith
lemma fhi_pos (y : ℕ) : (0:ℝ) < ((fhi y : ℚ) : ℝ) := by unfold fhi KK; push_cast; positivity
lemma fhi_le1 (y : ℕ) : ((fhi y : ℚ) : ℝ) ≤ 1 := by
  unfold fhi KK; push_cast
  rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ (y:ℝ) / 2 ^ 40 := by positivity
  linarith

lemma FA_mem01 {q l : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl0 : 0 < l) (hl1 : l < 1) :
    0 ≤ FA q l ∧ FA q l ≤ 1 := by
  rcases hq0.eq_or_lt with h | h
  · subst h; rw [FA_zero hl1]; norm_num
  rcases hq1.eq_or_lt with h' | h'
  · subst h'; rw [FA_one hl0]; norm_num
  rw [FA_eq_Fr h h' hl0 hl1]
  exact ⟨(Fr_pos _ _ h h' hl0 hl1).le, (Fr_lt1 _ _ h h' hl0 hl1).le⟩

/-- lower bound of `FA` on a box from the corner `(q0, l0)` -/
lemma FA_lower {q0 l0 : ℚ} {y0 : ℕ} {q l : ℝ} (hl00 : 0 < l0) (hq : (q0:ℝ) ≤ q) (hq1 : q ≤ 1)
    (hl : (l0:ℝ) ≤ l) (hl1 : l < 1) (hq0 : 0 ≤ q0) (hr : 0 < q0 → rok (rho q0 l0) y0 = true) :
    (((if q0 ≤ 0 then 0 else flo y0 : ℚ)) : ℝ) ≤ FA q l := by
  have hl0' : (0:ℝ) < l0 := by exact_mod_cast hl00
  have hlp : 0 < l := lt_of_lt_of_le hl0' hl
  split_ifs with hc
  · push_cast; exact (FA_mem01 (le_trans (by exact_mod_cast hq0) hq) hq1 hlp hl1).1
  · have hq00 : 0 < q0 := lt_of_not_ge hc
    have hq0' : (0:ℝ) < q0 := by exact_mod_cast hq00
    rcases hq1.eq_or_lt with he | hlt
    · subst he; rw [FA_one hlp]; exact flo_le1 y0
    have hq01 : (q0:ℝ) < 1 := lt_of_le_of_lt hq hlt
    have hq01' : q0 < 1 := by exact_mod_cast hq01
    have hl01 : (l0:ℝ) < 1 := lt_of_le_of_lt hl hl1
    have hl01' : l0 < 1 := by exact_mod_cast hl01
    obtain ⟨b1, _⟩ := F_bracket hq00 hq01' hl00 hl01' y0 (hr hq00)
    rw [FA_eq_Fr (lt_of_lt_of_le hq0' hq) hlt hlp hl1]
    exact b1.trans (Fr_mono hq0' hq hlt hl0' hl hl1)

/-- upper bound of `FA` on a box from the corner `(q1, l1)` -/
lemma FA_upper {q1 l1 : ℚ} {y1 : ℕ} {q l : ℝ} (hq : q ≤ (q1:ℝ)) (hq0 : 0 ≤ q) (hl : l ≤ (l1:ℝ))
    (hl0 : 0 < l) (hl11 : l1 < 1) (hq1 : q1 ≤ 1) (hr : q1 < 1 → rok (rho q1 l1) y1 = true) :
    FA q l ≤ (((if 1 ≤ q1 then 1 else fhi y1 : ℚ)) : ℝ) := by
  have hl1' : (l1:ℝ) < 1 := by exact_mod_cast hl11
  have hl1p : l < 1 := lt_of_le_of_lt hl hl1'
  split_ifs with hc
  · push_cast; exact (FA_mem01 hq0 (le_trans hq (by exact_mod_cast hq1)) hl0 hl1p).2
  · have hq11 : q1 < 1 := lt_of_not_ge hc
    have hq1' : (q1:ℝ) < 1 := by exact_mod_cast hq11
    rcases hq0.eq_or_lt with he | hlt
    · subst he; rw [FA_zero hl1p]; exact (fhi_pos y1).le
    have hq10 : (0:ℝ) < q1 := lt_of_lt_of_le hlt hq
    have hq10' : 0 < q1 := by exact_mod_cast hq10
    have hl10 : (0:ℝ) < l1 := lt_of_lt_of_le hl0 hl
    have hl10' : 0 < l1 := by exact_mod_cast hl10
    obtain ⟨_, b2⟩ := F_bracket hq10' hq11 hl10' hl11 y1 (hr hq11)
    rw [FA_eq_Fr hlt (lt_of_le_of_lt hq hq1') hl0 hl1p]
    exact (Fr_mono hlt hq hq1' hl0 hl hl1').trans b2

/-! ### the target inequality -/

/-- the certificate inequality at a point -/
def Good (S : Slab) (l q : ℝ) : Prop :=
  (FA q l - q) ^ 2 ≤ ((cc : ℚ) : ℝ) + ((S.bk : ℝ) + (S.sk : ℝ) * (l - (S.lk : ℝ))) * (q - l)

lemma beta_cast (S : Slab) (l : ℚ) : ((S.beta l : ℚ) : ℝ) = (S.bk : ℝ) + (S.sk : ℝ) * ((l:ℝ) - (S.lk : ℝ)) := by
  unfold Slab.beta; push_cast; ring

/-- `β(l)` lies between its values at the slab ends -/
lemma beta_between (S : Slab) {l0 l1 : ℚ} {l : ℝ} (h0 : (l0:ℝ) ≤ l) (h1 : l ≤ l1) :
    min ((S.beta l0 : ℚ) : ℝ) ((S.beta l1 : ℚ) : ℝ) ≤ (S.bk : ℝ) + (S.sk : ℝ) * (l - (S.lk : ℝ)) ∧
    (S.bk : ℝ) + (S.sk : ℝ) * (l - (S.lk : ℝ)) ≤ max ((S.beta l0 : ℚ) : ℝ) ((S.beta l1 : ℚ) : ℝ) := by
  rw [beta_cast, beta_cast]
  rcases le_total 0 (S.sk : ℝ) with hs | hs
  · constructor
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact le_trans (by nlinarith) (le_max_left _ _)

theorem crude_sound (S : Slab) (l0 l1 q0 q1 : ℚ) (y0 y1 : ℕ) (h : crude S l0 l1 q0 q1 y0 y1 = true)
    (hl0 : 0 < l0) (hl1 : l1 < 1) (hq0 : 0 ≤ q0) (hq1 : q1 ≤ 1) :
    ∀ l q : ℝ, (l0:ℝ) ≤ l → l ≤ l1 → (q0:ℝ) ≤ q → q ≤ q1 → Good S l q := by
  intro l q a1 a2 a3 a4
  simp only [crude, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨r0, r1⟩, hc⟩ := h
  have hl0' : (0:ℝ) < l0 := by exact_mod_cast hl0
  have hl1' : (l1:ℝ) < 1 := by exact_mod_cast hl1
  have hlp : 0 < l := lt_of_lt_of_le hl0' a1
  have hl1p : l < 1 := lt_of_le_of_lt a2 hl1'
  have hq0' : (0:ℝ) ≤ q0 := by exact_mod_cast hq0
  have hq1' : (q1:ℝ) ≤ 1 := by exact_mod_cast hq1
  have lo := FA_lower (y0 := y0) hl0 a3 (a4.trans hq1') a1 hl1p hq0 (fun hp => by
    rcases r0 with r | r
    · exact absurd r (not_le.mpr hp)
    · exact r)
  have up := FA_upper (y1 := y1) a4 (hq0'.trans a3) a2 hlp hl1 hq1 (fun hp => by
    rcases r1 with r | r
    · exact absurd r (not_le.mpr hp)
    · exact r)
  set FL : ℚ := if q0 ≤ 0 then 0 else flo y0
  set FH : ℚ := if 1 ≤ q1 then 1 else fhi y1
  have hcR : ((crb S l0 l1 q0 q1 FL FH : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hc
  unfold crb at hcR
  rw [Rat.cast_sub, Rat.cast_add, qmax_cast] at hcR
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_max, Rat.cast_pow, beta_cast] at hcR
  -- squared error
  have e1 : (FA q l - q) ^ 2 ≤ max (((FH:ℝ) - q0) ^ 2) (((q1:ℝ) - FL) ^ 2) := by
    have := sq_le_max (t := 0) (x := FA q l - q) (a := (FL:ℝ) - q1) (b := (FH:ℝ) - q0)
      (by linarith) (by linarith)
    simp only [sub_zero] at this
    rw [show ((FL:ℝ) - q1) ^ 2 = ((q1:ℝ) - FL) ^ 2 by ring, max_comm] at this
    exact this
  -- the β term
  obtain ⟨bb1, bb2⟩ := beta_between S a1 a2
  rw [beta_cast, beta_cast] at bb1 bb2
  set β := (S.bk : ℝ) + (S.sk : ℝ) * (l - (S.lk : ℝ))
  have e2 : β * (l - q) ≤ max (max (((S.bk : ℝ) + S.sk * ((l0:ℝ) - S.lk)) * ((l0:ℝ) - q1))
      (((S.bk : ℝ) + S.sk * ((l0:ℝ) - S.lk)) * ((l1:ℝ) - q0)))
      (max (((S.bk : ℝ) + S.sk * ((l1:ℝ) - S.lk)) * ((l0:ℝ) - q1))
      (((S.bk : ℝ) + S.sk * ((l1:ℝ) - S.lk)) * ((l1:ℝ) - q0))) := by
    rcases le_total ((S.bk : ℝ) + S.sk * ((l0:ℝ) - S.lk)) ((S.bk : ℝ) + S.sk * ((l1:ℝ) - S.lk)) with hb | hb
    · rw [min_eq_left hb] at bb1; rw [max_eq_right hb] at bb2
      exact mul_le_max4 bb1 bb2 (by linarith) (by linarith)
    · rw [min_eq_right hb] at bb1; rw [max_eq_left hb] at bb2
      have := mul_le_max4 bb1 bb2 (show (l0:ℝ) - q1 ≤ l - q by linarith) (show l - q ≤ (l1:ℝ) - q0 by linarith)
      rwa [max_comm (max _ _)] at this
  show (FA q l - q) ^ 2 ≤ ((cc:ℚ):ℝ) + β * (q - l)
  have e3 : β * (q - l) = -(β * (l - q)) := by ring
  rw [e3]
  linarith [e1, e2, hcR]

lemma hlo_nonneg {a b : ℚ} (ha0 : (0:ℝ) ≤ a) (ha1 : (a:ℝ) ≤ 1) (hb0 : (0:ℝ) ≤ b) (hb1 : (b:ℝ) ≤ 1) :
    (0:ℝ) ≤ ((hlo a b : ℚ) : ℝ) := by
  unfold hlo; push_cast
  exact le_min (mul_nonneg ha0 (by linarith)) (mul_nonneg hb0 (by linarith))

lemma hlo_pos {a b : ℚ} (ha0 : (0:ℝ) < a) (ha1 : (a:ℝ) < 1) (hb0 : (0:ℝ) < b) (hb1 : (b:ℝ) < 1) :
    (0:ℝ) < ((hlo a b : ℚ) : ℝ) := by
  unfold hlo; push_cast
  exact lt_min (mul_pos ha0 (by linarith)) (mul_pos hb0 (by linarith))

/-- interval of `c * y` for a constant `c` and `y ∈ [a, b]` -/
lemma const_mul_bounds (c : ℚ) {y : ℝ} {a b : ℚ} (h1 : (a:ℝ) ≤ y) (h2 : y ≤ b) :
    ((min (c * a) (c * b) : ℚ) : ℝ) ≤ (c:ℝ) * y ∧ (c:ℝ) * y ≤ ((max (c * a) (c * b) : ℚ) : ℝ) := by
  push_cast
  rcases le_total 0 (c:ℝ) with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
      (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
      (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩

theorem mvt_sound (S : Slab) (l0 l1 q0 q1 : ℚ) (y0 y1 yc : ℕ) (h : mvt S l0 l1 q0 q1 y0 y1 yc = true)
    (hl0 : 0 < l0) (hl : l0 ≤ l1) (hl1 : l1 < 1) (hq : q0 ≤ q1) :
    ∀ l q : ℝ, (l0:ℝ) ≤ l → l ≤ l1 → (q0:ℝ) ≤ q → q ≤ q1 → Good S l q := by
  intro l q hb1 hb2 hb3 hb4
  simp only [mvt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hq0d, hq1d⟩, hrc⟩, hr0⟩, hr1⟩, hm⟩ := h
  have hq0 : 0 < q0 := of_decide_eq_true hq0d
  have hq1 : q1 < 1 := of_decide_eq_true hq1d
  have hm' := of_decide_eq_true hm
  -- real facts about the box
  have L0 : (0:ℝ) < l0 := by exact_mod_cast hl0
  have L1 : (l1:ℝ) < 1 := by exact_mod_cast hl1
  have LL : (l0:ℝ) ≤ l1 := by exact_mod_cast hl
  have Q0 : (0:ℝ) < q0 := by exact_mod_cast hq0
  have Q1 : (q1:ℝ) < 1 := by exact_mod_cast hq1
  have QQ : (q0:ℝ) ≤ q1 := by exact_mod_cast hq
  have hlc0 : 0 < (l0 + l1) / 2 := by linarith
  have hlc1 : (l0 + l1) / 2 < 1 := by linarith
  have hqc0 : 0 < (q0 + q1) / 2 := by linarith
  have hqc1 : (q0 + q1) / 2 < 1 := by linarith
  obtain ⟨hc1, hc2⟩ := F_bracket hqc0 hqc1 hlc0 hlc1 yc hrc
  obtain ⟨e1, -⟩ := F_bracket hq0 (lt_of_le_of_lt hq hq1) hl0 (lt_of_le_of_lt hl hl1) y0 hr0
  obtain ⟨-, e2⟩ := F_bracket (lt_of_lt_of_le hq0 hq) hq1 (lt_of_lt_of_le hl0 hl) hl1 y1 hr1
  -- the bound, unfolded
  simp only [mvb] at hm'
  set FL : ℚ := flo y0 with hFL
  set FH : ℚ := fhi y1 with hFH
  set FcL : ℚ := flo yc
  set FcH : ℚ := fhi yc
  set lc : ℚ := (l0 + l1) / 2 with hlc
  set qc : ℚ := (q0 + q1) / 2 with hqc
  set g0 : ℚ := hlo FL FH
  set g1 : ℚ := hhi FL FH
  set a0 : ℚ := al * g0 / hhi q0 q1
  set a1 : ℚ := al * g1 / hlo q0 q1
  set c0 : ℚ := al * g0 / hhi l0 l1
  set c1 : ℚ := al * g1 / hlo l0 l1
  set d0 : ℚ := FL - q1
  set d1 : ℚ := FH - q0
  set bL : ℚ := min (S.beta l0) (S.beta l1)
  set bH : ℚ := max (S.beta l0) (S.beta l1)
  set gqL : ℚ := 2 * qmin (d0 * (a0 - 1)) (d0 * (a1 - 1)) (d1 * (a0 - 1)) (d1 * (a1 - 1)) - bH
  set gqH : ℚ := 2 * qmax (d0 * (a0 - 1)) (d0 * (a1 - 1)) (d1 * (a0 - 1)) (d1 * (a1 - 1)) - bL
  set sL : ℚ := min (S.sk * (q0 - l1)) (S.sk * (q1 - l0))
  set sH : ℚ := max (S.sk * (q0 - l1)) (S.sk * (q1 - l0))
  set glL : ℚ := 2 * qmin (d0 * c0) (d0 * c1) (d1 * c0) (d1 * c1) - sH + bL
  set glH : ℚ := 2 * qmax (d0 * c0) (d0 * c1) (d1 * c0) (d1 * c1) - sL + bH
  set psic : ℚ := max ((FcL - qc) ^ 2) ((FcH - qc) ^ 2) - S.beta lc * (qc - lc) - cc
  have hmR : (psic : ℝ) + ((l1:ℝ) - l0) / 2 * max (-(glL:ℝ)) glH + ((q1:ℝ) - q0) / 2 * max (-(gqL:ℝ)) gqH ≤ 0 := by
    have := (Rat.cast_le (K := ℝ)).mpr hm'
    push_cast at this
    linarith
  -- F on the box
  have FLp := flo_pos y0
  have FH1 := fhi_le1 y1
  have FL1 := flo_le1 y0
  have FHp := fhi_pos y1
  have Fbox : ∀ l' q' : ℝ, (l0:ℝ) ≤ l' → l' ≤ l1 → (q0:ℝ) ≤ q' → q' ≤ q1 →
      (FL:ℝ) ≤ Fr q' l' ∧ Fr q' l' ≤ FH := fun l' q' b1 b2 b3 b4 =>
    ⟨e1.trans (Fr_mono Q0 b3 (lt_of_le_of_lt b4 Q1) L0 b1 (lt_of_le_of_lt b2 L1)),
     (Fr_mono (lt_of_lt_of_le Q0 b3) b4 Q1 (lt_of_lt_of_le L0 b1) b2 L1).trans e2⟩
  have hg0 : (0:ℝ) ≤ g0 := hlo_nonneg FLp.le FL1 FHp.le FH1
  have hq01 : (0:ℝ) < ((hlo q0 q1 : ℚ) : ℝ) := hlo_pos Q0 (lt_of_le_of_lt QQ Q1) (lt_of_lt_of_le Q0 QQ) Q1
  have hl01 : (0:ℝ) < ((hlo l0 l1 : ℚ) : ℝ) := hlo_pos L0 (lt_of_le_of_lt LL L1) (lt_of_lt_of_le L0 LL) L1
  have halR : ((al:ℚ):ℝ) = α := by unfold al α; push_cast; ring
  have hαg0 : (0:ℝ) ≤ α * g0 := mul_nonneg α_pos.le hg0
  -- interval for `A = α F (1-F) / (x (1-x))` with `x ∈ [u0,u1]`
  have Abox : ∀ (u0 u1 : ℚ) (x F : ℝ), (0:ℝ) < ((hlo u0 u1 : ℚ) : ℝ) → (u0:ℝ) ≤ x → x ≤ u1 →
      (FL:ℝ) ≤ F → F ≤ FH →
      ((al * g0 / hhi u0 u1 : ℚ) : ℝ) ≤ α * F * (1 - F) / (x * (1 - x)) ∧
      α * F * (1 - F) / (x * (1 - x)) ≤ ((al * g1 / hlo u0 u1 : ℚ) : ℝ) := by
    intro u0 u1 x F hp b1 b2 b3 b4
    have i1 := hlo_le (a := FL) (b := FH) b3 b4
    have i2 := le_hhi (a := FL) (b := FH) b3 b4
    have j1 := hlo_le (a := u0) (b := u1) b1 b2
    have j2 := le_hhi (a := u0) (b := u1) b1 b2
    have := div_bounds (u := α * (F * (1 - F))) (v := x * (1 - x)) (u0 := α * g0) (u1 := α * g1)
      (v0 := ((hlo u0 u1 : ℚ) : ℝ)) (v1 := ((hhi u0 u1 : ℚ) : ℝ)) hαg0
      (mul_le_mul_of_nonneg_left i1 α_pos.le) (mul_le_mul_of_nonneg_left i2 α_pos.le) hp j1 j2
    push_cast; rw [halR]
    rw [show α * F * (1 - F) = α * (F * (1 - F)) by ring]
    exact this
  -- derivative bounds
  have hβb := fun l' (b1 : (l0:ℝ) ≤ l') (b2 : l' ≤ l1) => beta_between S b1 b2
  have dq_bound : ∀ l' q' : ℝ, (l0:ℝ) ≤ l' → l' ≤ l1 → (q0:ℝ) ≤ q' → q' ≤ q1 →
      |2 * (Fr q' l' - q') * (α * Fr q' l' * (1 - Fr q' l') / (q' * (1 - q')) - 1)
        - ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ)))| ≤ ((max (-gqL) gqH : ℚ) : ℝ) := by
    intro l' q' b1 b2 b3 b4
    obtain ⟨f1, f2⟩ := Fbox l' q' b1 b2 b3 b4
    obtain ⟨A1, A2⟩ : ((a0:ℚ):ℝ) ≤ α * Fr q' l' * (1 - Fr q' l') / (q' * (1 - q')) ∧
        α * Fr q' l' * (1 - Fr q' l') / (q' * (1 - q')) ≤ ((a1:ℚ):ℝ) :=
      Abox q0 q1 q' (Fr q' l') hq01 b3 b4 f1 f2
    obtain ⟨β1, β2⟩ := hβb l' b1 b2
    have D1 : ((d0:ℚ):ℝ) ≤ Fr q' l' - q' := by simp only [d0]; push_cast; linarith
    have D2 : Fr q' l' - q' ≤ ((d1:ℚ):ℝ) := by simp only [d1]; push_cast; linarith
    have m1 := mul_le_qmax (a := d0) (b := d1) (c := a0 - 1) (d := a1 - 1) D1 D2
      (y := α * Fr q' l' * (1 - Fr q' l') / (q' * (1 - q')) - 1)
      (by rw [Rat.cast_sub, Rat.cast_one]; linarith) (by rw [Rat.cast_sub, Rat.cast_one]; linarith)
    have m2 := qmin_le_mul (a := d0) (b := d1) (c := a0 - 1) (d := a1 - 1) D1 D2
      (y := α * Fr q' l' * (1 - Fr q' l') / (q' * (1 - q')) - 1)
      (by rw [Rat.cast_sub, Rat.cast_one]; linarith) (by rw [Rat.cast_sub, Rat.cast_one]; linarith)
    have hbL : ((bL:ℚ):ℝ) = min ((S.beta l0 : ℚ) : ℝ) ((S.beta l1 : ℚ) : ℝ) := by
      simp only [bL]; rw [Rat.cast_min]
    have hbH : ((bH:ℚ):ℝ) = max ((S.beta l0 : ℚ) : ℝ) ((S.beta l1 : ℚ) : ℝ) := by
      simp only [bH]; rw [Rat.cast_max]
    have β1' : ((bL:ℚ):ℝ) ≤ (S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ)) := by rw [hbL]; exact β1
    have β2' : (S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ)) ≤ ((bH:ℚ):ℝ) := by rw [hbH]; exact β2
    have u1 : ((gqL:ℚ):ℝ) ≤ 2 * (Fr q' l' - q') * (α * Fr q' l' * (1 - Fr q' l') / (q' * (1 - q')) - 1)
        - ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ))) := by
      simp only [gqL]; rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]; linarith
    have u2 : 2 * (Fr q' l' - q') * (α * Fr q' l' * (1 - Fr q' l') / (q' * (1 - q')) - 1)
        - ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ))) ≤ ((gqH:ℚ):ℝ) := by
      simp only [gqH]; rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]; linarith
    rw [abs_le]; push_cast
    constructor
    · have := le_max_left (-(gqL:ℝ)) (gqH:ℝ); linarith
    · have := le_max_right (-(gqL:ℝ)) (gqH:ℝ); linarith
  have dl_bound : ∀ l' q' : ℝ, (l0:ℝ) ≤ l' → l' ≤ l1 → (q0:ℝ) ≤ q' → q' ≤ q1 →
      |2 * (Fr q' l' - q') * (α * Fr q' l' * (1 - Fr q' l') / (l' * (1 - l')))
        - (S.sk : ℝ) * (q' - l') + ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ)))|
        ≤ ((max (-glL) glH : ℚ) : ℝ) := by
    intro l' q' b1 b2 b3 b4
    obtain ⟨f1, f2⟩ := Fbox l' q' b1 b2 b3 b4
    obtain ⟨A1, A2⟩ : ((c0:ℚ):ℝ) ≤ α * Fr q' l' * (1 - Fr q' l') / (l' * (1 - l')) ∧
        α * Fr q' l' * (1 - Fr q' l') / (l' * (1 - l')) ≤ ((c1:ℚ):ℝ) :=
      Abox l0 l1 l' (Fr q' l') hl01 b1 b2 f1 f2
    obtain ⟨β1, β2⟩ := hβb l' b1 b2
    have D1 : ((d0:ℚ):ℝ) ≤ Fr q' l' - q' := by simp only [d0]; push_cast; linarith
    have D2 : Fr q' l' - q' ≤ ((d1:ℚ):ℝ) := by simp only [d1]; push_cast; linarith
    have m1 := mul_le_qmax (a := d0) (b := d1) (c := c0) (d := c1) D1 D2 A1 A2
    have m2 := qmin_le_mul (a := d0) (b := d1) (c := c0) (d := c1) D1 D2 A1 A2
    have hbL : ((bL:ℚ):ℝ) = min ((S.beta l0 : ℚ) : ℝ) ((S.beta l1 : ℚ) : ℝ) := by
      simp only [bL]; rw [Rat.cast_min]
    have hbH : ((bH:ℚ):ℝ) = max ((S.beta l0 : ℚ) : ℝ) ((S.beta l1 : ℚ) : ℝ) := by
      simp only [bH]; rw [Rat.cast_max]
    have β1' : ((bL:ℚ):ℝ) ≤ (S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ)) := by rw [hbL]; exact β1
    have β2' : (S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ)) ≤ ((bH:ℚ):ℝ) := by rw [hbH]; exact β2
    obtain ⟨s1, s2⟩ := const_mul_bounds S.sk (y := q' - l') (a := q0 - l1) (b := q1 - l0)
      (by push_cast; linarith) (by push_cast; linarith)
    have hsL : ((sL:ℚ):ℝ) ≤ (S.sk : ℝ) * (q' - l') := s1
    have hsH : (S.sk : ℝ) * (q' - l') ≤ ((sH:ℚ):ℝ) := s2
    have u1 : ((glL:ℚ):ℝ) ≤ 2 * (Fr q' l' - q') * (α * Fr q' l' * (1 - Fr q' l') / (l' * (1 - l')))
        - (S.sk : ℝ) * (q' - l') + ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ))) := by
      simp only [glL]; rw [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]; linarith
    have u2 : 2 * (Fr q' l' - q') * (α * Fr q' l' * (1 - Fr q' l') / (l' * (1 - l')))
        - (S.sk : ℝ) * (q' - l') + ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ))) ≤ ((glH:ℚ):ℝ) := by
      simp only [glH]; rw [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]; linarith
    rw [abs_le]; push_cast
    constructor
    · have := le_max_left (-(glL:ℝ)) (glH:ℝ); linarith
    · have := le_max_right (-(glL:ℝ)) (glH:ℝ); linarith
  -- the function Ψ
  let Ψ : ℝ → ℝ → ℝ := fun l' q' =>
    (Fr q' l' - q') ^ 2 - ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ))) * (q' - l') - ((cc:ℚ):ℝ)
  have qcR : ((qc:ℚ):ℝ) = ((q0:ℝ) + q1) / 2 := by simp only [qc]; push_cast; ring
  have lcR : ((lc:ℚ):ℝ) = ((l0:ℝ) + l1) / 2 := by simp only [lc]; push_cast; ring
  have hqcI : ((qc:ℚ):ℝ) ∈ Set.Icc (q0:ℝ) q1 := by rw [qcR]; constructor <;> linarith
  have hlcI : ((lc:ℚ):ℝ) ∈ Set.Icc (l0:ℝ) l1 := by rw [lcR]; constructor <;> linarith
  -- step 1: in q at fixed l
  have st1 : Ψ l q - Ψ l qc ≤ ((max (-gqL) gqH : ℚ) : ℝ) * |q - qc| := by
    apply mv_step (a := q0) (b := q1)
      (f' := fun q' => 2 * (Fr q' l - q') * (α * Fr q' l * (1 - Fr q' l) / (q' * (1 - q')) - 1)
        - ((S.bk : ℝ) + (S.sk : ℝ) * (l - (S.lk : ℝ))))
    · intro x hx
      have hd := hasDerivAt_Fr_q x l (lt_of_lt_of_le Q0 hx.1) (lt_of_le_of_lt hx.2 Q1)
        (lt_of_lt_of_le L0 hb1) (lt_of_le_of_lt hb2 L1)
      have hb : HasDerivAt (fun x : ℝ => ((S.bk : ℝ) + (S.sk : ℝ) * (l - (S.lk : ℝ))) * (x - l)) 
          (((S.bk : ℝ) + (S.sk : ℝ) * (l - (S.lk : ℝ))) * 1) x :=
        ((hasDerivAt_id x).sub_const l).const_mul _
      have := (((hd.sub (hasDerivAt_id x)).pow 2).sub hb).sub_const ((cc:ℚ):ℝ)
      refine HasDerivAt.congr_deriv this ?_
      simp only [Pi.sub_apply, id]; push_cast; ring
    · intro x hx; exact dq_bound l x hb1 hb2 hx.1 hx.2
    · exact ⟨hb3, hb4⟩
    · exact hqcI
  -- step 2: in l at q = qc
  have st2 : Ψ l qc - Ψ lc qc ≤ ((max (-glL) glH : ℚ) : ℝ) * |l - lc| := by
    apply mv_step (a := l0) (b := l1)
      (f := fun l' => Ψ l' qc)
      (f' := fun l' => 2 * (Fr qc l' - qc) * (α * Fr qc l' * (1 - Fr qc l') / (l' * (1 - l')))
        - (S.sk : ℝ) * (qc - l') + ((S.bk : ℝ) + (S.sk : ℝ) * (l' - (S.lk : ℝ))))
    · intro x hx
      have hd := hasDerivAt_Fr_l (qc:ℝ) x (lt_of_lt_of_le Q0 hqcI.1) (lt_of_le_of_lt hqcI.2 Q1)
        (lt_of_lt_of_le L0 hx.1) (lt_of_le_of_lt hx.2 L1)
      have hb : HasDerivAt (fun x : ℝ => (S.bk : ℝ) + (S.sk : ℝ) * (x - (S.lk : ℝ))) (S.sk : ℝ) x := by
        have := ((hasDerivAt_id x).sub_const (S.lk:ℝ)).const_mul (S.sk:ℝ) |>.const_add (S.bk:ℝ)
        simpa using this
      have hq : HasDerivAt (fun x : ℝ => ((qc:ℚ):ℝ) - x) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub ((qc:ℚ):ℝ)
      have := (((hd.sub_const ((qc:ℚ):ℝ)).pow 2).sub (hb.mul hq)).sub_const ((cc:ℚ):ℝ)
      refine HasDerivAt.congr_deriv this ?_
      push_cast; ring
    · intro x hx; exact dl_bound x qc hx.1 hx.2 hqcI.1 hqcI.2
    · exact ⟨hb1, hb2⟩
    · exact hlcI
  -- step 3: at the center
  have st3 : Ψ lc qc ≤ (psic : ℝ) := by
    have h1 := sq_le_max (t := ((qc:ℚ):ℝ)) hc1 hc2
    simp only [Ψ, psic]
    rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_pow, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_sub, Rat.cast_sub, beta_cast]
    linarith
  have hGq : (0:ℝ) ≤ ((max (-gqL) gqH : ℚ) : ℝ) := (abs_nonneg _).trans (dq_bound l q hb1 hb2 hb3 hb4)
  have hGl : (0:ℝ) ≤ ((max (-glL) glH : ℚ) : ℝ) := (abs_nonneg _).trans (dl_bound l q hb1 hb2 hb3 hb4)
  have hq' : |q - qc| ≤ ((q1:ℝ) - q0) / 2 := by rw [qcR, abs_le]; constructor <;> linarith [hb3, hb4]
  have hl' : |l - lc| ≤ ((l1:ℝ) - l0) / 2 := by rw [lcR, abs_le]; constructor <;> linarith
  have e1 := mul_le_mul_of_nonneg_left hq' hGq
  have e2 := mul_le_mul_of_nonneg_left hl' hGl
  have hmax1 : ((max (-gqL) gqH : ℚ) : ℝ) = max (-(gqL:ℝ)) (gqH:ℝ) := by push_cast; rfl
  have hmax2 : ((max (-glL) glH : ℚ) : ℝ) = max (-(glL:ℝ)) (glH:ℝ) := by push_cast; rfl
  rw [hmax1] at e1; rw [hmax2] at e2
  have tot : Ψ l q ≤ 0 := by nlinarith
  unfold Good
  rw [FA_eq_Fr (lt_of_lt_of_le Q0 hb3) (lt_of_le_of_lt hb4 Q1) (lt_of_lt_of_le L0 hb1) (lt_of_le_of_lt hb2 L1)]
  simp only [Ψ] at tot
  linarith

theorem chk_sound (S : Slab) (t : BT) : ∀ (l0 l1 q0 q1 : ℚ), chk S t l0 l1 q0 q1 = true →
    0 < l0 → l0 ≤ l1 → l1 < 1 → 0 ≤ q0 → q0 ≤ q1 → q1 ≤ 1 →
    ∀ l q : ℝ, (l0:ℝ) ≤ l → l ≤ l1 → (q0:ℝ) ≤ q → q ≤ q1 → Good S l q := by
  induction t with
  | lc y0 y1 =>
    intro l0 l1 q0 q1 h hl0 _ hl1 hq0 _ hq1
    exact crude_sound S l0 l1 q0 q1 y0 y1 h hl0 hl1 hq0 hq1
  | lm y0 y1 yc =>
    intro l0 l1 q0 q1 h hl0 hl hl1 _ hq _
    exact mvt_sound S l0 l1 q0 q1 y0 y1 yc h hl0 hl hl1 hq
  | sq a b iha ihb =>
    intro l0 l1 q0 q1 h hl0 hl hl1 hq0 hq hq1 l q b1 b2 b3 b4
    simp only [chk, Bool.and_eq_true] at h
    by_cases hm : q ≤ (((q0 + q1) / 2 : ℚ) : ℝ)
    · exact iha l0 l1 q0 ((q0 + q1) / 2) h.1 hl0 hl hl1 hq0 (by linarith) (by linarith) l q b1 b2 b3 hm
    · exact ihb l0 l1 ((q0 + q1) / 2) q1 h.2 hl0 hl hl1 (by linarith) (by linarith) hq1 l q b1 b2
        (le_of_lt (not_le.mp hm)) b4
  | sl a b iha ihb =>
    intro l0 l1 q0 q1 h hl0 hl hl1 hq0 hq hq1 l q b1 b2 b3 b4
    simp only [chk, Bool.and_eq_true] at h
    by_cases hm : l ≤ (((l0 + l1) / 2 : ℚ) : ℝ)
    · exact iha l0 ((l0 + l1) / 2) q0 q1 h.1 hl0 (by linarith) (by linarith) hq0 hq hq1 l q b1 hm b3 b4
    · exact ihb ((l0 + l1) / 2) l1 q0 q1 h.2 (by linarith) (by linarith) hl1 hq0 hq hq1 l q
        (le_of_lt (not_le.mp hm)) b2 b3 b4

end PriorAgnosticAgg.C35

open PriorAgnosticAgg PriorAgnosticAgg.C35 in
theorem solution (S : Slab) (t : BT) (l0 l1 q0 q1 : ℚ) (h : chk S t l0 l1 q0 q1 = true)
    (hl0 : 0 < l0) (hl : l0 ≤ l1) (hl1 : l1 < 1) (hq0 : 0 ≤ q0) (hq : q0 ≤ q1) (hq1 : q1 ≤ 1)
    (l q : ℝ) (h1 : (l0:ℝ) ≤ l) (h2 : l ≤ l1) (h3 : (q0:ℝ) ≤ q) (h4 : q ≤ q1) :
    (fAlpha 0.5168 q l - q) ^ 2 ≤ ((cc:ℚ):ℝ) + ((S.bk:ℝ) + (S.sk:ℝ) * (l - (S.lk:ℝ))) * (q - l) :=
  chk_sound S t l0 l1 q0 q1 h hl0 hl hl1 hq0 hq hq1 l q h1 h2 h3 h4
