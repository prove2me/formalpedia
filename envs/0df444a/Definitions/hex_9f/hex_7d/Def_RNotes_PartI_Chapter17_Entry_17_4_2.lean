-- Prove2me | Definitions.hex_9f.hex_7d.Def_RNotes_PartI_Chapter17_Entry_17_4_2
-- name    : RNotes_PartI_Chapter17_Entry_17_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:08:45.76708+00:00
-- url     : https://prove2.me/theorems/9f7dc075-bdf5-5765-8a23-cea4a5700219
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_4_2
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_4_2 of the rnote repository at 70aab5fc.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_43.hex_a8.Def_RNotes_PartI_Chapter17_Entry_17_3_17

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.4.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.4.2.
The statement is the proposition `RNotes.PartI.Chapter17.e17402` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_4_2

open RNotes RNotes.PartI.Chapter17

/-- Algebraic root selection for the corrected degree-23 identity. -/
private lemma degree23_root_selection (x y r : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hx1 : x < 1) (hy1 : y < 1)
    (hr : 0 < r) (hc : r^3 = 4*(x*y))
    (hs : (1+x^2+y^2+r^2)^2 = 2*(1+x^4+y^4)) :
    1-x-y=r := by
  have hvlt : x*y < 1 := by
    nlinarith only [hx1, mul_pos hx (sub_pos.mpr hy1)]
  have hr2 : r < 2 := by
    by_contra! hle
    have hsq : 4 ≤ r^2 := by
      nlinarith only [sq_nonneg (r-2), hle]
    have hm := mul_le_mul_of_nonneg_right hsq hr.le
    nlinarith only [hm, hle, hc, hvlt]
  have hrsq : r^2 < 4 := by
    have hm := mul_pos (sub_pos.mpr hr2)
      (show 0 < 2+r by linarith only [hr])
    nlinarith only [hm]
  have hvr : x*y < r := by
    nlinarith only [mul_lt_mul_of_pos_right hrsq hr, hc]
  have hu : x+y < 1+r := by
    have hm := mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hy1)
    nlinarith only [hm, hvr]
  have hf :
      ((x+y)^2-(1-r)^2)*((x+y)^2-((1+r)^2+r^3))=0 := by
    linear_combination -hs + (1-(x+y)^2+r^2)*hc
  have hother : (x+y)^2-((1+r)^2+r^3) ≠ 0 := by
    apply ne_of_lt
    have hm := mul_pos (sub_pos.mpr hu)
      (show 0 < 1+r+(x+y) by linarith only [hr,hx,hy])
    nlinarith only [hm, pow_pos hr 3]
  have huSq : (x+y)^2=(1-r)^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hother)
  have hlow : r^3 ≤ (x+y)^2 := by
    nlinarith only [sq_nonneg (x-y), hc]
  have hr1 : r < 1 := by
    by_contra! hle
    have hsq : 1 ≤ r^2 := by
      nlinarith only [sq_nonneg (r-1), hle]
    have hm := mul_le_mul_of_nonneg_right hsq hr.le
    have hc1 : 1 ≤ r^3 := by nlinarith only [hm, hle]
    have hh := mul_pos hr (sub_pos.mpr hr2)
    nlinarith only [huSq, hlow, hc1, hh]
  have hf' : (x+y-(1-r))*(x+y+(1-r))=0 := by
    linear_combination huSq
  have hpos : 0 < x+y+(1-r) := by linarith only [hx,hy,hr1]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hf').resolve_right hpos.ne')
  linarith only [he]

private lemma degree23_cube_eq {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : x^3=y^3) : x=y := by
  have hf : (x-y)*(x^2+x*y+y^2)=0 := by
    linear_combination h
  have hp : 0 < x^2+x*y+y^2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')

/-- Entry 17.4.2: `e17402` holds for all parameters. -/
theorem entry_17_4_2 (a b:ℝ) : RNotes.PartI.Chapter17.e17402 a b := by
  unfold e17402
  intro hdeg
  have h17 := RNotes.PartI.Chapter17.Entry_17_3_17.entry_17_3_17 a b hdeg
  rcases hdeg with ⟨ha,ha1,hb,hb1,_⟩
  let x := A a b
  let y := B a b
  have hab : 0 < a*b := mul_pos ha hb
  have hcomp : 0 < (1-a)*(1-b) := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)
  have hx : 0 < x := Real.rpow_pos_of_pos hab _
  have hy : 0 < y := Real.rpow_pos_of_pos hcomp _
  have hx1 : x < 1 := by
    have ht : a*b < 1 := by
      nlinarith only [ha1, mul_pos ha (sub_pos.mpr hb1)]
    dsimp [x,A,rp]
    simpa using Real.rpow_lt_rpow hab.le ht
      (by norm_num : (0 : ℝ) < 1/8)
  have hy1 : y < 1 := by
    have ht : (1-a)*(1-b) < 1 := by
      nlinarith only [ha, mul_pos (sub_pos.mpr ha1) hb]
    dsimp [y,B,rp]
    simpa using Real.rpow_lt_rpow hcomp.le ht
      (by norm_num : (0 : ℝ) < 1/8)
  have hx8 : x^8=a*b := by
    dsimp [x,A,rp]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 8) hab.le (by decide))
  have hy8 : y^8=(1-a)*(1-b) := by
    dsimp [y,B,rp]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 8) hcomp.le (by decide))
  have hxquarter : rp (a*b) (1/4)=x^2 := by
    rw [← hx8,show x^8=(x^2)^4 by ring]
    unfold rp
    first | exact (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg x) (by decide))
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg x) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg x) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [one_div,Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg x) (by decide))
  have hyquarter : rp ((1-a)*(1-b)) (1/4)=y^2 := by
    rw [← hy8,show y^8=(y^2)^4 by ring]
    unfold rp
    first | exact (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg y) (by decide))
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg y) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg y) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [one_div,Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg y) (by decide))
  have hxroot : Real.sqrt (a*b)=x^4 := by
    rw [← hx8,show x^8=(x^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hyroot : Real.sqrt ((1-a)*(1-b))=y^4 := by
    rw [← hy8,show y^8=(y^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hC : C a b=x*y := by
    unfold C rp
    rw [show a*b*(1-a)*(1-b)=(a*b)*((1-a)*(1-b)) by ring]
    change ((a*b)*((1-a)*(1-b))) ^ ((1:ℝ)/8) =
      (a*b) ^ ((1:ℝ)/8) * ((1-a)*(1-b)) ^ ((1:ℝ)/8)
    exact Real.mul_rpow hab.le hcomp.le
  have hR : R a b=4*(x*y) := by
    unfold R
    rw [hC]
  have hRpos : 0 < R a b := by
    rw [hR]
    exact mul_pos (by norm_num) (mul_pos hx hy)
  let r := rp (R a b) (1/3)
  have hr : 0 < r := Real.rpow_pos_of_pos hRpos _
  have hr3 : r^3=R a b := by
    dsimp [r,rp]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 3) hRpos.le (by decide))
  have hc : r^3=4*(x*y) := hr3.trans hR
  have hRp : rp (R a b) (2/3)=r^2 := by
    change (R a b) ^ ((2:ℝ)/3) = ((R a b) ^ ((1:ℝ)/3)) ^ (2:ℕ)
    have he : ((1:ℝ)/3) * ((2:ℕ):ℝ) = (2:ℝ)/3 := by norm_num
    simpa only [he] using (Real.rpow_mul_natCast hRpos.le ((1:ℝ)/3) 2)
  let p := a*b*(1-a)*(1-b)
  have hp : 0 < p := by
    dsimp only [p]
    exact mul_pos (mul_pos hab (sub_pos.mpr ha1)) (sub_pos.mpr hb1)
  have hp8 : p=(x*y)^8 := by
    dsimp only [p]
    rw [show a*b*(1-a)*(1-b)=(a*b)*((1-a)*(1-b)) by ring,
      ← hx8,← hy8,mul_pow]
  have hpquarter : rp p (1/4)=(x*y)^2 := by
    rw [hp8,show (x*y)^8=((x*y)^2)^4 by ring]
    unfold rp
    first | exact (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg (x*y)) (by decide))
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg (x*y)) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg (x*y)) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [one_div,Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast (n := 4) (sq_nonneg (x*y)) (by decide))
  let t := rp 2 (1/3)*rp p (1/12)
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hp _)
  have h2cube : (rp 2 (1/3))^3=2 := by
    unfold rp
    first | exact (Real.rpow_inv_natCast_pow (n := 3) (by norm_num : (0:ℝ) ≤ 2) (by decide))
          | (have hsimpa_aux := (Real.rpow_inv_natCast_pow (n := 3) (by norm_num : (0:ℝ) ≤ 2) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (Real.rpow_inv_natCast_pow (n := 3) (by norm_num : (0:ℝ) ≤ 2) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [one_div,Nat.cast_ofNat] using (Real.rpow_inv_natCast_pow (n := 3) (by norm_num : (0:ℝ) ≤ 2) (by decide))
  have hpcube : (rp p (1/12))^3=rp p (1/4) := by
    change (p ^ ((1:ℝ)/12)) ^ (3:ℕ) = p ^ ((1:ℝ)/4)
    have he : ((1:ℝ)/12) * ((3:ℕ):ℝ) = (1:ℝ)/4 := by norm_num
    simpa only [he] using (Real.rpow_mul_natCast hp.le ((1:ℝ)/12) 3).symm
  have ht3 : t^3=2*(x*y)^2 := by
    dsimp only [t]
    rw [mul_pow,h2cube,hpcube,hpquarter]
  have hrt : r^2=2*t := by
    apply degree23_cube_eq (pow_pos hr _) (mul_pos (by norm_num) ht)
    calc
      (r^2)^3 = (r^3)^2 := by ring
      _ = (4*(x*y))^2 := by rw [hc]
      _ = 8*t^3 := by rw [ht3]; ring
      _ = (2*t)^3 := by ring
  have hS : S a b=(1+x^2+y^2+r^2)/2 := by
    change S a b=(1/2)*(1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4))+t at h17
    rw [hxquarter,hyquarter] at h17
    linarith only [h17,hrt]
  have hSsq : S a b ^ 2=(1+x^4+y^4)/2 := by
    unfold S
    rw [hxroot,hyroot,Real.sq_sqrt (by positivity)]
  have hpoly : (1+x^2+y^2+r^2)^2=2*(1+x^4+y^4) := by
    rw [hS] at hSsq
    linear_combination 4*hSsq
  have hlin : 1-x-y=r :=
    degree23_root_selection x y r hx hy hx1 hy1 hr hc hpoly
  have hP : P a b=r := hlin
  have hQ : Q a b=r^2 := by
    unfold Q
    rw [hS,hC]
    change (1+x^2+y^2+r^2)/2-x-y+x*y=r^2
    calc
      _ = ((1-x-y)^2+r^2)/2 := by ring
      _ = _ := by rw [hlin] <;> ring
  exact ⟨by rw [hP,hQ],hQ.trans hRp.symm⟩

end RNotes.PartI.Chapter17.Entry_17_4_2


