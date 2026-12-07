-- Prove2me | Definitions.hex_c3.hex_e6.Def_RNotes_PartI_Chapter17_Entry_17_2_2
-- name    : RNotes_PartI_Chapter17_Entry_17_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:22:14.84477+00:00
-- url     : https://prove2.me/theorems/c3e64ede-f819-55dd-a8cf-de7a46f1f682
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_2 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_2e.hex_fa.Def_RNotes_PartI_Chapter03_Entry_3_2_11

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.2.
The statement is the proposition `RNotes.PartI.Chapter17.e17202` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_2

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter02.T1RRAnalytic

private theorem f_eq_E (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    f q = E q := by
  have h := poch_cast q q (by simpa [abs_of_pos h0] using h1)
  simpa only [f, Complex.ofReal_re] using (congrArg Complex.re h).symm

private theorem u_data (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < set1u q ∧
      1 / (RNotes.PartI.Chapter02.R q)^5 -
        (RNotes.PartI.Chapter02.R q)^5 - 11 = (set1u q)^6 := by
  have h50 : 0 < q^5 := pow_pos h0 5
  have h51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hroot : (q^((1 : ℝ)/6))^6 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  unfold set1u rp
  rw [f_eq_E q h0 h1, f_eq_E (q^5) h50 h51]
  refine ⟨div_pos (E_pos q h0 h1)
    (mul_pos (Real.rpow_pos_of_pos h0 _) (E_pos (q^5) h50 h51)), ?_⟩
  have hroot' : (Real.rpow q ((1 : ℝ)/6))^6 = q := hroot
  rw [rr_fifth_real q h0 h1, div_pow, mul_pow, hroot']

private theorem v_three (q : ℝ) (h0 : 0 < q) :
    set1v q 3 = set1u (q^3) := by
  have hr : (q^3)^((1 : ℝ)/6) = q^((3 : ℝ)/6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hr' : Real.rpow (q^3) ((1 : ℝ)/6) =
      Real.rpow q ((3 : ℝ)/6) := hr
  unfold set1v set1u rp
  rw [hr']
  norm_num [show (q^3)^5 = q^15 by ring]

-- Positivity of the quintic defect selects the small positive RR branch.
private theorem rr_order (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < 1-11*b^5-b^10)
    (hc : (b-a^3)*(1+a*b^3)-3*a^2*b^2 = 0) : b < a := by
  have hb1 : b < 1 := by
    by_contra! hh
    have hp : (1 : ℝ)^5 ≤ b^5 := by gcongr
    norm_num at hp
    nlinarith only [hd, hp, sq_nonneg (b^5)]
  have h5 : 0 < 5-3*b := by linarith
  have h2 : 0 < 2-b := by linarith
  have hQ : 0 < 1+b+2*b^2+3*b^3+b^4*(5-3*b)+b^6*(2-b)+b^8 := by
    positivity
  have hf : (1-b-b^2)*(1+b+2*b^2+3*b^3+b^4*(5-3*b)+
      b^6*(2-b)+b^8) = 1-11*b^5-b^10 := by ring
  have hg : 0 < 1-b-b^2 := by
    by_contra! hng
    have hm := mul_nonpos_of_nonpos_of_nonneg hng hQ.le
    rw [hf] at hm
    exact (not_le_of_gt hd) hm
  have h1b : 0 < 1-b := sub_pos.mpr hb1
  have hbb : 0 < (b-b^3)*(1+b*b^3)-3*b^2*b^2 := by
    rw [show (b-b^3)*(1+b*b^3)-3*b^2*b^2 =
      b*(1-b-b^2)*(1+b+b^2*(1-b)+b^4) by ring]
    positivity
  by_contra! hab
  have hbs : 0 ≤ 1-b^2 := sub_nonneg.mpr
    (pow_lt_one₀ hb.le hb1 (by decide : (2 : ℕ) ≠ 0)).le
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab
  have hdiff : 0 ≤ (b-a)*(b^2*(1-b^2)+a*b+a^2+
      b^3*(b^3+b^2*a+b*a^2+a^3)+3*b^2*(a+b)) := by positivity
  have he : (b-a^3)*(1+a*b^3)-3*a^2*b^2 =
      ((b-b^3)*(1+b*b^3)-3*b^2*b^2) +
      (b-a)*(b^2*(1-b^2)+a*b+a^2+
        b^3*(b^3+b^2*a+b*a^2+a^3)+3*b^2*(a+b)) := by ring
  rw [he] at hc
  linarith only [hc, hbb, hdiff]

-- Integer polynomial division gives the following explicit multiplier.
-- The kernel checks it by ring normalization, not external computation.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem square_certificate (a b : ℝ)
    (hc : (b-a^3)*(1+a*b^3)-3*a^2*b^2 = 0) :
    ((1-11*b^5-b^10)^2*a^10-(1-11*a^5-a^10)^2*b^10)^2 -
      (1-11*a^5-a^10)*(1-11*b^5-b^10)*(a^5*b^5)*
        ((1-11*a^5-a^10)*(1-11*b^5-b^10)+125*(a^5*b^5)+
          9*((1-11*a^5-a^10)*b^5+(1-11*b^5-b^10)*a^5))^2 = 0 := by
  linear_combination (
      a^36*(-b^17)
      + a^35*(b^14)
      + a^34*(3*b^16 - b^11)
      + a^33*(-b^18 - 6*b^13 + b^8)
      + a^32*(-8*b^15 + 9*b^10 - b^5)
      + a^31*(b^32 + 15*b^27 + 45*b^22 - 24*b^17 - 19*b^12 + 3*b^7)
      + a^30*(-b^29 - 15*b^24 - 46*b^19 + 45*b^14 - 8*b^9)
      + a^29*(-3*b^31 - 44*b^26 - 120*b^21 + 109*b^16 + 15*b^11 - b^6)
      + a^28*(b^33 + 21*b^28 + 134*b^23 + 234*b^18 - 271*b^13 + 21*b^8)
      + a^27*(8*b^30 + 111*b^25 + 225*b^20 - 540*b^15 + 199*b^10 - 15*b^5)
      + a^26*(9*b^32 + 199*b^27 + 1215*b^22 + 622*b^17 - 450*b^12 + 44*b^7)
      + a^25*(b^34 - 15*b^29 - 442*b^24 - 1776*b^19 + 836*b^14 - 111*b^9)
      + a^24*(-19*b^31 - 450*b^26 - 2844*b^21 - 396*b^16 + 442*b^11 - 15*b^6)
      + a^23*(6*b^33 + 271*b^28 + 3102*b^23 + 9019*b^18 - 3102*b^13 + 134*b^8)
      + a^22*(b^35 + 45*b^30 + 836*b^25 + 4869*b^20 - 6373*b^15 + 1215*b^10 - 45*b^5)
      + a^21*(8*b^32 + 540*b^27 + 6373*b^22 + 10752*b^17 - 2844*b^12 + 120*b^7)
      + a^20*(3*b^34 + 109*b^29 - 396*b^24 - 14805*b^19 + 4869*b^14 - 225*b^9)
      + a^19*(b^36 + 24*b^31 - 622*b^26 - 10752*b^21 - 14805*b^16 + 1776*b^11 - 46*b^6)
      + a^18*(-b^33 + 234*b^28 + 9019*b^23 + 70788*b^18 - 9019*b^13 + 234*b^8 + b^3)
      + a^17*(46*b^30 + 1776*b^25 + 14805*b^20 - 10752*b^15 + 622*b^10 + 24*b^5 - 1)
      + a^16*(225*b^27 + 4869*b^22 + 14805*b^17 - 396*b^12 - 109*b^7 + 3*b^2)
      + a^15*(120*b^29 + 2844*b^24 + 10752*b^19 - 6373*b^14 + 540*b^9 - 8*b^4)
      + a^14*(45*b^31 + 1215*b^26 + 6373*b^21 + 4869*b^16 - 836*b^11 + 45*b^6 - b)
      + a^13*(-134*b^28 - 3102*b^23 - 9019*b^18 + 3102*b^13 - 271*b^8 + 6*b^3)
      + a^12*(-15*b^30 - 442*b^25 - 396*b^20 + 2844*b^15 - 450*b^10 + 19*b^5)
      + a^11*(-111*b^27 - 836*b^22 - 1776*b^17 + 442*b^12 - 15*b^7 - b^2)
      + a^10*(-44*b^29 - 450*b^24 - 622*b^19 + 1215*b^14 - 199*b^9 + 9*b^4)
      + a^9*(-15*b^31 - 199*b^26 - 540*b^21 - 225*b^16 + 111*b^11 - 8*b^6)
      + a^8*(21*b^28 + 271*b^23 + 234*b^18 - 134*b^13 + 21*b^8 - b^3)
      + a^7*(b^30 + 15*b^25 - 109*b^20 - 120*b^15 + 44*b^10 - 3*b^5)
      + a^6*(8*b^27 + 45*b^22 + 46*b^17 - 15*b^12 + b^7)
      + a^5*(3*b^29 + 19*b^24 - 24*b^19 - 45*b^14 + 15*b^9 - b^4)
      + a^4*(b^31 + 9*b^26 + 8*b^21)
      + a^3*(-b^28 - 6*b^23 + b^18)
      + a^2*(b^25 + 3*b^20)
      + a^1*(-b^22)
      + (b^19)) * hc

private theorem real_algebra (a b X Y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hX0 : 0 < X) (hY0 : 0 < Y)
    (hX : 1/a^5-a^5-11 = X) (hY : 1/b^5-b^5-11 = Y)
    (hc : (b-a^3)*(1+a*b^3)-3*a^2*b^2 = 0) :
    X < Y ∧ (Y^2-X^2)^2 = X*Y*(X*Y+125+9*(X+Y))^2 := by
  have hX' : X*a^5 = 1-11*a^5-a^10 := by
    rw [← hX]
    field_simp [ha.ne'] <;> ring
  have hY' : Y*b^5 = 1-11*b^5-b^10 := by
    rw [← hY]
    field_simp [hb.ne'] <;> ring
  have hd : 0 < 1-11*b^5-b^10 := by
    rw [← hY']
    positivity
  have hba := rr_order a b ha hb hd hc
  have hpow : b^5 < a^5 := by gcongr
  have hrec : 1/a^5 < 1/b^5 := by
    apply (div_lt_div_iff₀ (pow_pos ha 5) (pow_pos hb 5)).2
    simpa using hpow
  refine ⟨by linarith only [hX, hY, hpow, hrec], ?_⟩
  have hp := square_certificate a b hc
  rw [← hX', ← hY'] at hp
  have hz : (a^20*b^20)*((Y^2-X^2)^2-X*Y*(X*Y+125+9*(X+Y))^2) = 0 := by
    linear_combination hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

private theorem finish (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : (u*v)^3*(u^6*v^6+125+9*(u^6+v^6)) = (v^6)^2-(u^6)^2) :
    (u*v)^3+(5/(u*v))^3 =
      -((u/v)^6-(v/u)^6)-9*((u/v)^3+(v/u)^3) := by
  have he : ((u*v)^3+(5/(u*v))^3 -
      (-((u/v)^6-(v/u)^6)-9*((u/v)^3+(v/u)^3)))*(u*v)^6 = 0 := by
    calc
      _ = (u*v)^3*(u^6*v^6+125+9*(u^6+v^6))-((v^6)^2-(u^6)^2) := by
        field_simp [hu.ne', hv.ne'] <;> ring
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))

/-- Entry 17.2.2: `e17202` holds for all parameters. -/
theorem entry_17_2_2 (q : ℝ) : RNotes.PartI.Chapter17.e17202 q := by
  intro hq
  obtain ⟨h0, h1⟩ := hq
  have h30 : 0 < q^3 := pow_pos h0 3
  have h31 : q^3 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨hu, hU⟩ := u_data q h0 h1
  obtain ⟨hv, hV⟩ := u_data (q^3) h30 h31
  let a := RNotes.PartI.Chapter02.R q
  let b := RNotes.PartI.Chapter02.R (q^3)
  let u := set1u q
  let v := set1u (q^3)
  let X := u^6
  let Y := v^6
  let T := (u*v)^3
  let C := X*Y+125+9*(X+Y)
  have ha : 0 < a := R_pos q h0 h1
  have hb : 0 < b := R_pos (q^3) h30 h31
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  have hX0 : 0 < X := pow_pos hu' 6
  have hY0 : 0 < Y := pow_pos hv' 6
  have hc : (b-a^3)*(1+a*b^3)-3*a^2*b^2 = 0 :=
    sub_eq_zero.mpr
      (RNotes.PartI.Chapter03.Entry_3_2_11.entry_3_2_11 q h0 h1)
  obtain ⟨hXY, hs⟩ := real_algebra a b X Y ha hb hX0 hY0 hU hV hc
  have hT2 : T^2 = X*Y := by dsimp [T, X, Y]; ring
  have hT0 : 0 < T := pow_pos (mul_pos hu' hv') 3
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hsqLT : X^2 < Y^2 := by gcongr
  have hD0 : 0 < Y^2-X^2 := sub_pos.mpr hsqLT
  have hs' : (T*C)^2 = (Y^2-X^2)^2 := by
    rw [mul_pow, hT2]
    exact hs.symm
  have hf : (T*C-(Y^2-X^2))*(T*C+(Y^2-X^2)) = 0 := by
    linear_combination hs'
  have hsum : T*C+(Y^2-X^2) ≠ 0 :=
    (add_pos (mul_pos hT0 hC0) hD0).ne'
  have he : T*C = Y^2-X^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hsum)
  change (set1u q*set1v q 3)^3+(5/(set1u q*set1v q 3))^3 =
    -((set1u q/set1v q 3)^6-(set1v q 3/set1u q)^6) -
      9*((set1u q/set1v q 3)^3+(set1v q 3/set1u q)^3)
  rw [v_three q h0]
  exact finish u v hu' hv' he

end RNotes.PartI.Chapter17.Entry_17_2_2


