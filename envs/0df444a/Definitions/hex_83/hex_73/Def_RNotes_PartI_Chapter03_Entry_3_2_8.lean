-- Prove2me | Definitions.hex_83.hex_73.Def_RNotes_PartI_Chapter03_Entry_3_2_8
-- name    : RNotes_PartI_Chapter03_Entry_3_2_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:08:12.688083+00:00
-- url     : https://prove2.me/theorems/8373561b-6216-5b6c-8bfa-dfda2f0714e3
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_8
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_8 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.8

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed pages
89--90 (one-based PDF pages 99--100); lost notebook p. 364.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.08-P01`.

Verbatim (rendered pages read by eye):

    Entry 3.2.8 (p. 364). If
        2u := 11 + 125 q f⁶(−q⁵)/f⁶(−q)                          (3.2.3)
    and
        2v := 1 + 5 q f(−q²⁵)/f(−q),                              (3.2.4)
    then
        √5 / (1 + ((√5 − 1)/2) ⁵√(√(u² + 1) − u))
          = √5 / (1 + ((√5 − 1)/2) (√(v² + 1) − v))
          = (1 + √5)/2 + R(q⁵).                                   (3.2.5)

Notation as in Entry 3.2.7 (real `R`, `f` of `RNotes.PartI.Chapter02.Basic`).
Domain: real `0 < q < 1` (the radicals are taken positive; the book gives no
domain; the proof on p. 90 uses positive `q`).

Numerical check (mpmath, 40 digits): residuals ≤ 1.2e-40 at `q = 0.3, 0.07`
and 9.4e-31 (first equality) / 4.6e-41 (second) at `q = 0.6`.  Verdict: TRUE.

Proof: Via the defect telescoping identity and Möbius transformation.
Uses RRRealQuinticConsequences.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_8

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open RNotes.PartI.Chapter03.RRRealQuinticConsequences

/-- `u` of (3.2.3). -/
noncomputable def u (q : ℝ) : ℝ :=
  (11 + 125 * q * f (-q ^ 5) ^ 6 / f (-q) ^ 6) / 2

/-- `v` of (3.2.4). -/
noncomputable def v (q : ℝ) : ℝ :=
  (1 + 5 * q * f (-q ^ 25) / f (-q)) / 2

/-- Entry 3.2.8, (3.2.5). -/
theorem entry_3_2_8 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Real.sqrt 5 / (1 + (Real.sqrt 5 - 1) / 2 *
        (Real.sqrt (u q ^ 2 + 1) - u q) ^ ((1 : ℝ) / 5)) =
      (1 + Real.sqrt 5) / 2 + R (q ^ 5) ∧
    Real.sqrt 5 / (1 + (Real.sqrt 5 - 1) / 2 * (Real.sqrt (v q ^ 2 + 1) - v q)) =
      (1 + Real.sqrt 5) / 2 + R (q ^ 5) := by
  let z := R (q^5)
  let b := (Real.sqrt 5-1)/2
  let P := T2Analytic.P q
  let T := 1-z-z^2
  let x := (b-z)/(1+b*z)
  have h50 : 0 < q^5 := pow_pos hq0 _
  have h51 := pow_disk q hq0 hq1 5 (by decide)
  have hz : 0 < z := R_pos (q^5) h50 h51
  have hP : 0 < P := T2Analytic.P_pos q hq0 hq1
  have hpdef : P=1/z-1-z := T2Analytic.first_power q hq0 hq1
  have hpz : P*z=T := by
    rw [hpdef]
    dsimp [T]
    field_simp [hz.ne'] <;> ring
  have hT : 0 < T := hpz ▸ mul_pos hP hz
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hs1 : 1 < Real.sqrt 5 := by
    by_contra! h
    have hmul := mul_nonneg hs0 (sub_nonneg.mpr h)
    nlinarith only [hmul,h,hs]
  have hb0 : 0 < b := by dsimp [b]; linarith only [hs1]
  have hb : b^2+b=1 := by
    dsimp [b]
    linear_combination (1/4)*hs
  have hzb : z < b := by
    by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h)
      (by positivity : 0 ≤ z+b+1)
    dsimp [T] at hT
    nlinarith only [hmul,hT,hb]
  have hd : 0 < 1+b*z := by positivity
  have hx : 0 < x := div_pos (sub_pos.mpr hzb) hd
  have hnum : (1+b*z)^2-(b-z)*(1+b*z)-(b-z)^2=5*b*z := by
    linear_combination (z^2-z-1)*hb
  have hden : (b-z)*(1+b*z)=b*T := by
    dsimp [T]
    linear_combination z*hb
  have hxP : (1/x-1-x)*P=5 := by
    rw [hpdef]
    calc
      _ = ((1+b*z)^2-(b-z)*(1+b*z)-(b-z)^2) /
          ((b-z)*(1+b*z)) * (T/z) := by
        dsimp [x,T]
        field_simp [hz.ne',hd.ne',(sub_pos.mpr hzb).ne'] <;> ring
      _ = (5*b*z)/(b*T)*(T/z) := by rw [hnum,hden]
      _ = 5 := by field_simp [hb0.ne',hT.ne',hz.ne'] <;> ring
  have hxP' : 1/x-1-x=5/P := (eq_div_iff hP.ne').2 hxP
  have hL : L P=defect (q^5) := by
    rw [hpdef,← inv5_poly z hz.ne']
    exact defect_eq (q^5) h50 h51
  have hAB : defect q*defect (q^5)=P^6 := defect_mul q hq0 hq1
  have hA0 := (defect_pos q hq0 hq1).ne'
  have hB0 := (defect_pos (q^5) h50 h51).ne'
  have hx5 : 1/x^5-x^5-11=125/defect q := by
    rw [inv5_poly x hx.ne',hxP',L_reciprocal P hP.ne',hL,← hAB]
    field_simp [hA0,hB0] <;> ring
  have hE0 := (E_pos q hq0 hq1).ne'
  have hE5 := (E_pos (q^5) h50 h51).ne'
  have hE25 := (E_pos (q^25) (pow_pos hq0 _)
    (pow_disk q hq0 hq1 25 (by decide))).ne'
  have hU' : 125/defect q=125*q*E (q^5)^6/E q^6 := by
    unfold defect
    field_simp [hq0.ne',hE0,hE5] <;> ring
  have hV' : 5/P=5*q*E (q^25)/E q := by
    dsimp [P,T2Analytic.P]
    field_simp [hq0.ne',hE0,hE25] <;> ring
  have hu : 2*u q=1/x^5-x^5 := by
    unfold u
    simp only [f_neg]
    change 2*((11+125*q*E (q^5)^6/E q^6)/2)=1/x^5-x^5
    linarith only [hx5,hU']
  have hv : 2*v q=1/x-x := by
    unfold v
    simp only [f_neg]
    change 2*((1+5*q*E (q^25)/E q)/2)=1/x-x
    linarith only [hxP',hV']
  have hrad1 : Real.sqrt ((u q)^2+1)-u q=x^5 :=
    radical_inverse (pow_pos hx 5) hu
  have hrad2 : Real.sqrt ((v q)^2+1)-v q=x :=
    radical_inverse hx hv
  have hroot : (x^5)^((1:ℝ)/5)=x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    norm_num
  have hmob : Real.sqrt 5/(1+b*x)=(1+Real.sqrt 5)/2+z := by
    apply (div_eq_iff (by positivity : 1+b*x ≠ 0)).2
    have hc : (1+Real.sqrt 5)/2=1+b := by dsimp [b]; ring
    have hs' : Real.sqrt 5=1+2*b := by dsimp [b]; ring
    rw [hc,hs']
    dsimp [x]
    field_simp [hd.ne'] <;> linear_combination (z-b)*hb
  change Real.sqrt 5/(1+b*((Real.sqrt ((u q)^2+1)-u q)^((1:ℝ)/5))) =
      (1+Real.sqrt 5)/2+z ∧
    Real.sqrt 5/(1+b*(Real.sqrt ((v q)^2+1)-v q)) =
      (1+Real.sqrt 5)/2+z
  rw [hrad1,hroot,hrad2]
  exact ⟨hmob,hmob⟩

end RNotes.PartI.Chapter03.Entry_3_2_8


