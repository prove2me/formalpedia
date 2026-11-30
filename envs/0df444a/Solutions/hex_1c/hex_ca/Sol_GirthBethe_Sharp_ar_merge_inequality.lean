-- Prove2me | solution 1 for GirthBethe.Sharp.ar_merge_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:23.63625+00:00
-- url     : https://prove2.me/submissions/4a7665e5-b454-46cb-8c93-f93e93731547

import Mathlib

namespace GBx_ARL

open Real

/-- `2 log z ≤ z - z⁻¹` for `z ≥ 1`. -/
lemma two_log_le (z : ℝ) (hz : 1 ≤ z) : 2 * Real.log z ≤ z - z⁻¹ := by
  have hz0 : 0 < z := by linarith
  have h1 : Real.log z ≤ Real.sinh (Real.log z) :=
    Real.self_le_sinh_iff.2 (Real.log_nonneg hz)
  rw [Real.sinh_log hz0] at h1
  linarith

/-- `log (v/u) ≤ (v - u)/√(u v)` for `0 < u ≤ v`. -/
lemma log_div_le (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
    Real.log (v / u) ≤ (v - u) / Real.sqrt (u * v) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  set z := Real.sqrt (v / u) with hzdef
  have hvu : 1 ≤ v / u := by rw [le_div_iff₀ hu]; linarith
  have hz1 : 1 ≤ z := by rw [hzdef]; exact Real.one_le_sqrt.2 hvu
  have hz0 : 0 < z := by linarith
  have hlog : Real.log (v / u) = 2 * Real.log z := by
    rw [hzdef, Real.log_sqrt (by positivity)]; ring
  have key := two_log_le z hz1
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hz' : z = Real.sqrt v / Real.sqrt u := by rw [hzdef, Real.sqrt_div' _ hu.le]
  have hsuv : Real.sqrt (u * v) = Real.sqrt u * Real.sqrt v := Real.sqrt_mul hu.le v
  have e1 : z - z⁻¹ = (v - u) / Real.sqrt (u * v) := by
    rw [hz', hsuv, inv_div]
    have := Real.sq_sqrt hu.le; have := Real.sq_sqrt hv.le
    field_simp
    nlinarith
  rw [hlog]; linarith

/-- the needed log bound along a fixed-sum segment. -/
lemma seg_bound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hC : (x + y) ^ 2 + 3 * (x + y) ≤ 2) :
    Real.log ((1 - x) / (1 - y)) ≤ 4 * (y - x) / (2 + (x + y)) := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hC1 : x + y ≤ 10 / 17 := by nlinarith
  have hu : 0 < 1 - y := by linarith
  have h := log_div_le (1 - y) (1 - x) hu (by linarith)
  have hprod : (2 + (x + y)) ^ 2 / 16 ≤ (1 - y) * (1 - x) := by nlinarith
  have hsq : (2 + (x + y)) / 4 ≤ Real.sqrt ((1 - y) * (1 - x)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hpos : 0 < (2 + (x + y)) / 4 := by positivity
  have h2 : (1 - x - (1 - y)) / Real.sqrt ((1 - y) * (1 - x)) ≤ (y - x) / ((2 + (x + y)) / 4) := by
    have : 1 - x - (1 - y) = y - x := by ring
    rw [this]
    exact div_le_div_of_nonneg_left (by linarith) hpos hsq
  calc Real.log ((1 - x) / (1 - y)) ≤ _ := h
    _ ≤ _ := h2
    _ = 4 * (y - x) / (2 + (x + y)) := by field_simp

/-- `g x = (1-x) log (1-x)`. -/
noncomputable def g (x : ℝ) : ℝ := (1 - x) * Real.log (1 - x)

lemma hasDerivAt_g (x : ℝ) (hx : x < 1) : HasDerivAt g (-Real.log (1 - x) - 1) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - x)) x :=
    h1.log (by linarith)
  have h3 := h1.mul h2
  have hne : (1 - x) ≠ 0 := by linarith
  have e : (-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)) = -Real.log (1 - x) - 1 := by
    field_simp; ring
  rw [e] at h3
  exact h3

/-- the key two-variable inequality `g(r+s) - g(r) - g(s) ≤ 4 r s/(2 + r + s)`. -/
lemma g_super (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s)
    (hC : (r + s) ^ 2 + 3 * (r + s) ≤ 2) :
    g (r + s) - g r - g s ≤ 4 * r * s / (2 + (r + s)) := by
  set C := r + s with hCdef
  have hC0 : 0 ≤ C := by linarith
  have hC1 : C ≤ 10 / 17 := by nlinarith
  let F : ℝ → ℝ := fun x => g C - g x - g (C - x) - 4 * x * (C - x) / (2 + C)
  let F' : ℝ → ℝ := fun x => (Real.log (1 - x) + 1) - (Real.log (1 - (C - x)) + 1) -
      4 * (C - 2 * x) / (2 + C)
  have hderiv : ∀ x, x < 1 → C - x < 1 → HasDerivAt F (F' x) x := by
    intro x hx hx'
    have hg1 := hasDerivAt_g x hx
    have hg2 : HasDerivAt (fun x => g (C - x)) (-(-Real.log (1 - (C - x)) - 1)) x := by
      have hh : HasDerivAt (fun y : ℝ => C - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub C
      have := (hasDerivAt_g (C - x) hx').comp x hh
      exact this.congr_deriv (by ring)
    have hq : HasDerivAt (fun x : ℝ => 4 * x * (C - x) / (2 + C))
        ((4 * (C - x) + 4 * x * (-1)) / (2 + C)) x := by
      have a1 : HasDerivAt (fun x : ℝ => 4 * x) 4 x := by
        simpa using (hasDerivAt_id x).const_mul 4
      have a2 : HasDerivAt (fun x : ℝ => C - x) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub C
      exact (a1.mul a2).div_const (2 + C)
    have := ((hasDerivAt_const x (g C)).sub hg1).sub hg2 |>.sub hq
    refine this.congr_deriv ?_
    show _ = (Real.log (1 - x) + 1) - (Real.log (1 - (C - x)) + 1) - 4 * (C - 2 * x) / (2 + C)
    have : (2 + C) ≠ 0 := by linarith
    field_simp
    ring
  have hanti : AntitoneOn F (Set.Icc 0 (C / 2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (C / 2)) (f' := F')
    · intro x hx
      have : x < 1 := by linarith [hx.2]
      have : C - x < 1 := by linarith [hx.1]
      exact (hderiv x (by linarith [hx.2]) (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x (by linarith [hx.2]) (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hb := seg_bound x (C - x) hx.1.le (by linarith [hx.2]) (by
        have : x + (C - x) = C := by ring
        rw [this]; exact hC)
      have e : x + (C - x) = C := by ring
      rw [e] at hb
      have hlog : Real.log ((1 - x) / (1 - (C - x))) =
          Real.log (1 - x) - Real.log (1 - (C - x)) :=
        Real.log_div (by linarith [hx.2]) (by linarith [hx.1])
      rw [hlog] at hb
      simp only [F']
      have : 4 * (C - x - x) / (2 + C) = 4 * (C - 2 * x) / (2 + C) := by ring_nf
      linarith
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (C / 2) := ⟨le_refl _, by linarith⟩
  have hr' : r ∈ Set.Icc 0 (C / 2) := ⟨hr, by linarith⟩
  have := hanti h0 hr' hr
  have hF0 : F 0 = 0 := by simp [F, g]
  have hFr : F r = g C - g r - g s - 4 * r * s / (2 + C) := by
    simp only [F]
    have : C - r = s := by rw [hCdef]; ring
    rw [this]
  rw [hF0, hFr] at this
  linarith

lemma g_super' (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hC : (r + s) ^ 2 + 3 * (r + s) ≤ 2) :
    g (r + s) - g r - g s ≤ 4 * r * s / (2 + (r + s)) := by
  rcases le_total r s with h | h
  · exact g_super r s hr hs h hC
  · have := g_super s r hs hr h (by rw [add_comm s r]; exact hC)
    rw [add_comm s r] at this
    have e : 4 * s * r / (2 + (r + s)) = 4 * r * s / (2 + (r + s)) := by ring
    linarith

/-- `r log(1 - s/(a+s)) ≤ -2 r s/(2a + s)` for `a = q + r`. -/
lemma term_bound (q r s : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * Real.log (1 - s / (q + r + s)) ≤ -(2 * r * s / (2 * (q + r) + s)) := by
  rcases hr.eq_or_lt with h | h
  · subst h; simp
  have ha : 0 < q + r := by linarith
  have e : 1 - s / (q + r + s) = ((1 + s / (q + r)))⁻¹ := by
    field_simp
    ring
  rw [e, Real.log_inv]
  have hl := Real.le_log_one_add_of_nonneg (x := s / (q + r)) (by positivity)
  have e2 : 2 * (s / (q + r)) / (s / (q + r) + 2) = 2 * s / (2 * (q + r) + s) := by
    field_simp; ring
  rw [e2] at hl
  have : 2 * r * s / (2 * (q + r) + s) = r * (2 * s / (2 * (q + r) + s)) := by ring
  rw [this]
  nlinarith

end GBx_ARL

open GBx_ARL in
theorem solution (q r s t : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsum : q + r + s + t = 1) (hγ : (r + s) ^ 2 + 3 * (r + s) ≤ 2) :
    r * Real.log (1 - s / (q + r + s)) + s * Real.log (1 - r / (r + s + t)) -
        2 * ((1 - r) * Real.log (1 - r)) - 2 * ((1 - s) * Real.log (1 - s)) +
        2 * ((1 - r - s) * Real.log (1 - r - s)) ≤ 0 := by
  have h1 := term_bound q r s hq hr hs
  have h2 := term_bound t s r ht hs hr
  have e2 : t + s + r = r + s + t := by ring
  rw [e2] at h2
  have hg := g_super' r s hr hs hγ
  simp only [g] at hg
  have e3 : 1 - (r + s) = 1 - r - s := by ring
  rw [e3] at hg
  -- harmonic bound
  have hharm : 2 * r * s / (2 * (q + r) + s) + 2 * s * r / (2 * (t + s) + r) ≥
      8 * r * s / (2 + (r + s)) := by
    rcases hr.eq_or_lt with h | h
    · subst h; simp
    rcases hs.eq_or_lt with h' | h'
    · subst h'; simp
    have hX : 0 < 2 * (q + r) + s := by linarith
    have hY : 0 < 2 * (t + s) + r := by linarith
    have hXY : 2 * (q + r) + s + (2 * (t + s) + r) = 2 + (r + s) := by linarith
    rw [ge_iff_le, div_add_div _ _ hX.ne' hY.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← hXY]
    have hrs : 0 < r * s := mul_pos h h'
    nlinarith [sq_nonneg ((2 * (q + r) + s) - (2 * (t + s) + r)), hrs]
  have : 8 * r * s / (2 + (r + s)) = 2 * (4 * r * s / (2 + (r + s))) := by ring
  linarith
