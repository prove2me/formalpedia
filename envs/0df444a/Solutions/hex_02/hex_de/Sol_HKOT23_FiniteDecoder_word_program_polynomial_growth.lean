-- Prove2me | solution 1 for HKOT23.FiniteDecoder.word_program_polynomial_growth
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:55.095832+00:00
-- url     : https://prove2.me/submissions/fc66cfaa-0662-4ef4-91ed-8fcab3491295

import Mathlib

set_option autoImplicit false
set_option linter.all false

private theorem elementary_monomial_bound (Z : ℝ) (hZ : 1 ≤ Z) {e E : ℕ} (h : e ≤ E) :
    Z^e ≤ Z^E := pow_le_pow_right₀ hZ h

theorem solution (Z X : ℝ) (hZ : 1 ≤ Z) (hXZ : Z ≤ X)
    (b h L f v d m gates : ℕ)
    (hb : (b:ℝ) ≤ Z) (hh : (h:ℝ) ≤ Z)
    (hL : (L:ℝ) ≤ Z) (hf : (f:ℝ) ≤ Z) (hv : (v:ℝ) ≤ Z)
    (hd : (d:ℝ) ≤ X) (hm : (m:ℝ) ≤ X) (hgates : (gates:ℝ) ≤ X) :
    let g := f+1+2*((b+4)*L)
    let e := b+2+h+g
    let p := (1+b+e)*v
    let r := 8+6*L+f+h+b+e+2*p
    let q := (f+h)*v
    let length : ℕ := 7+m*(L*2*d*d*(2*gates)+9*d^3*L+26*d*d)+2*d*d*(m+2) +
      (9*d^3*v + d*(4*d) + (2*d+3)*d) + 2*d
    2*(r:ℝ)+(q:ℝ) ≤ 300*Z^3 ∧
      3*(3+64*(2*(r:ℝ)+1)^2*length)+2*((2*(d:ℝ))*(2*(r:ℝ))) ≤ 1000000000*X^11 := by
  intro g e p r q length
  have Hx : 1 ≤ X := hZ.trans hXZ
  have hZnn : 0 ≤ Z := by linarith
  have hXnn : 0 ≤ X := by linarith
  have hz1 := elementary_monomial_bound Z hZ (show 1 ≤ 3 by decide)
  have hz2 := elementary_monomial_bound Z hZ (show 2 ≤ 3 by decide)
  have hz0 := elementary_monomial_bound Z hZ (show 0 ≤ 3 by decide)
  simp only [pow_zero,pow_one] at hz1 hz0
  have hg : (g:ℝ) ≤ 12*Z^2 := by
    change ((f+1+2*((b+4)*L):ℕ):ℝ) ≤ _
    push_cast
    calc
      _ ≤ Z+1+2*((Z+4)*Z) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hZnn (sub_nonneg.mpr hZ)]
  have he : (e:ℝ) ≤ 16*Z^2 := by
    change ((b+2+h+g:ℕ):ℝ) ≤ _
    push_cast
    nlinarith [mul_nonneg hZnn (sub_nonneg.mpr hZ)]
  have hp : (p:ℝ) ≤ 18*Z^3 := by
    change (((1+b+e)*v:ℕ):ℝ) ≤ _
    push_cast
    calc
      _ ≤ (1+Z+16*Z^2)*Z := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hZnn (sub_nonneg.mpr hZ),
        mul_nonneg (sq_nonneg Z) (sub_nonneg.mpr hZ)]
  have hr : (r:ℝ) ≤ 70*Z^3 := by
    change ((8+6*L+f+h+b+e+2*p:ℕ):ℝ) ≤ _
    push_cast
    nlinarith
  have hq : (q:ℝ) ≤ 2*Z^2 := by
    change (((f+h)*v:ℕ):ℝ) ≤ _
    push_cast
    calc
      _ ≤ (Z+Z)*Z := by gcongr
      _ = _ := by ring
  refine ⟨by linarith,?_⟩
  have hR : (r:ℝ) ≤ 70*X^3 := hr.trans (by gcongr)
  have hLen : (length:ℝ) ≤ 80*X^5 := by
    change ((7+m*(L*2*d*d*(2*gates)+9*d^3*L+26*d*d)+2*d*d*(m+2)+
      (9*d^3*v+d*(4*d)+(2*d+3)*d)+2*d:ℕ):ℝ) ≤ _
    push_cast
    have H_L : (L:ℝ) ≤ X := hL.trans hXZ
    have H_v : (v:ℝ) ≤ X := hv.trans hXZ
    calc
      _ ≤ 7+X*(X*2*X*X*(2*X)+9*X^3*X+26*X*X)+2*X*X*(X+2)+
          (9*X^3*X+X*(4*X)+(2*X+3)*X)+2*X := by gcongr
      _ ≤ _ := by
        have h0 := elementary_monomial_bound X Hx (show 0 ≤ 5 by decide)
        have h1 := elementary_monomial_bound X Hx (show 1 ≤ 5 by decide)
        have h2 := elementary_monomial_bound X Hx (show 2 ≤ 5 by decide)
        have h3 := elementary_monomial_bound X Hx (show 3 ≤ 5 by decide)
        have h4 := elementary_monomial_bound X Hx (show 4 ≤ 5 by decide)
        simp only [pow_zero,pow_one] at h0 h1
        linarith
  have hFactor : 2*(r:ℝ)+1 ≤ 141*X^3 := by
    have HX := elementary_monomial_bound X Hx (show 0 ≤ 3 by decide)
    norm_num only [pow_zero] at HX
    linarith
  calc
    _ ≤ 3*(3+64*(141*X^3)^2*(80*X^5))+2*((2*X)*(2*(70*X^3))) := by gcongr
    _ ≤ _ := by
      have h0 := elementary_monomial_bound X Hx (show 0 ≤ 11 by decide)
      have h4 := elementary_monomial_bound X Hx (show 4 ≤ 11 by decide)
      norm_num only [pow_zero] at h0
      linarith
