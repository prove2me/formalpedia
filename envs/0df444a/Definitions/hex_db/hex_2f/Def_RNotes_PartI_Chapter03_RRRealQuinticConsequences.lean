-- Prove2me | Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences
-- name    : RNotes_PartI_Chapter03_RRRealQuinticConsequences
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:59:08.704231+00:00
-- url     : https://prove2.me/theorems/db2fc1e1-a0a2-566f-8481-db39371a8a59
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRRealQuinticConsequences
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRRealQuinticConsequences` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRRealQuinticConsequences of the rnote repository at 10f18208.

import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Real quintic consequences for Entry 3.2.8, 3.2.9, 3.2.14

This file provides the shared infrastructure for proving Entry 3.2.8, 3.2.9, and 3.2.14.

Key results:
1. defect: The sixth-power eta ratio
2. defect_eq: Relates defect to R(q)
3. defect_mul: The telescoping identity defect(q)*defect(q^5) = P(q)^6
4. defect_fricke: The Fricke product identity
5. radical_inverse: Solving 2t = 1/x - x for x
6. L: The polynomial relating inverse-fifth-power to defect
-/

namespace RNotes.PartI.Chapter03.RRRealQuinticConsequences

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open RNotes.PartI.Chapter02.Entry_2_5_1

/-- The sixth-power eta ratio: D(q) = E(q)^6/(q E(q^5)^6). -/
noncomputable def defect (q : ℝ) : ℝ :=
  E q ^ 6 / (q * E (q ^ 5) ^ 6)

/-- Powers stay in the unit disk. -/
theorem pow_disk (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : q ^ n < 1 :=
  pow_lt_one₀ hq0.le hq1 hn

/-- Positivity of the defect. -/
theorem defect_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < defect q := by
  unfold defect
  exact div_pos (pow_pos (E_pos q hq0 hq1) 6)
    (mul_pos hq0
      (pow_pos (E_pos (q^5) (pow_pos hq0 _) (pow_disk q hq0 hq1 5 (by decide))) 6))

/-- The defect equals 1/R^5 - R^5 - 11. -/
theorem defect_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    1 / (R q)^5 - (R q)^5 - 11 = defect q :=
  rr_fifth_real q hq0 hq1

/-- The telescoping identity: defect(q) * defect(q^5) = P(q)^6. -/
theorem defect_mul (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    defect q * defect (q^5) = (T2Analytic.P q)^6 := by
  have h5 := pow_disk q hq0 hq1 5 (by decide)
  have h25 := pow_disk q hq0 hq1 25 (by decide)
  have hE5 := (E_pos (q^5) (pow_pos hq0 _) h5).ne'
  have hE25 := (E_pos (q^25) (pow_pos hq0 _) h25).ne'
  unfold defect T2Analytic.P
  rw [show (q^5)^5=q^25 by ring]
  field_simp [hq0.ne', hE5, hE25] <;> ring

/-- Positive solution of the inverse-minus-variable equation. -/
theorem radical_inverse {x t : ℝ} (hx : 0 < x)
    (h : 2*t=1/x-x) :
    Real.sqrt (t^2+1)-t=x := by
  have hh : 2*t*x+x^2=1 := by
    rw [h]
    field_simp [hx.ne'] <;> ring
  have htx : 0 ≤ t+x := by
    have hi := one_div_pos.mpr hx
    linarith only [h,hi,hx]
  have hsq : (t+x)^2=t^2+1 := by
    nlinarith only [hh]
  have hs : (Real.sqrt (t^2+1))^2=(t+x)^2 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ t^2+1),hsq]
  have he := T1RRAlgebra.sq_unique (Real.sqrt_nonneg _) htx hs
  linarith only [he]

/-- The polynomial L(p) = p^5 + 5p^4 + 15p^3 + 25p^2 + 25p. -/
def L (p : ℝ) : ℝ := p^5+5*p^4+15*p^3+25*p^2+25*p

/-- Relates inverse-fifth-power to L. -/
theorem inv5_poly (z : ℝ) (hz : z ≠ 0) :
    1/z^5-z^5-11=L (1/z-1-z) := by
  unfold L
  field_simp [hz] <;> ring

/-- Reciprocity for L. -/
theorem L_reciprocal (p : ℝ) (hp : p ≠ 0) :
    L (5/p)=125*L p/p^6 := by
  unfold L
  field_simp [hp] <;> ring

/-- The sixth-power eta ratio on the imaginary axis. -/
theorem defect_eta (y : ℝ) (hy : 0 < y) :
    defect (nome251 y) =
      (etaR251 y ^ 2 / etaR251 (5*y) ^ 2)^3 := by
  let q := nome251 y
  let a := Real.exp (-Real.pi*y/12)
  let b := Real.exp (-Real.pi*(5*y)/12)
  have hq0 : 0 < q := nome251_pos y
  have hq1 : q < 1 := nome251_lt_one y hy
  have hE5 := (E_pos (q^5) (pow_pos hq0 _)
    (pow_disk q hq0 hq1 5 (by decide))).ne'
  have hb0 : b ≠ 0 := Real.exp_ne_zero _
  have ha : etaR251 y = a*E q := rfl
  have hnome : nome251 (5*y) = q^5 := by
    simpa [q] using nome251_mul_nat y 5
  have hb : etaR251 (5*y) = b*E (q^5) := by
    unfold etaR251
    rw [hnome]
    rfl
  have hexp : a^6*q=b^6 := by
    dsimp [a,b,q,nome251]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hcoef : a^6/b^6=1/q := by
    field_simp [hb0,hq0.ne']
    nlinarith only [hexp]
  rw [ha,hb]
  change E q^6/(q*E (q^5)^6) =
    ((a*E q)^2/(b*E (q^5))^2)^3
  calc
    _ = (1/q)*(E q^6/E (q^5)^6) := by ring
    _ = (a^6/b^6)*(E q^6/E (q^5)^6) := by rw [hcoef]
    _ = _ := by field_simp [hb0,hE5] <;> ring

/-- The Fricke product identity for the defect. -/
theorem defect_fricke (y z : ℝ) (hy : 0 < y) (hz : 0 < z)
    (hyz : y*z=1/5) :
    defect (nome251 y)*defect (nome251 z)=125 := by
  have h1 : 1/y=5*z := by
    apply (div_eq_iff hy.ne').2
    nlinarith only [hyz]
  have h2 : 1/(5*y)=z := by
    apply (div_eq_iff (by positivity : 5*y ≠ 0)).2
    nlinarith only [hyz]
  have hη1 := etaR251_inv_sq y hy
  have hη5 := etaR251_inv_sq (5*y) (by positivity : 0 < 5*y)
  rw [h1] at hη1
  rw [h2] at hη5
  have hηy := (etaR251_pos y hy).ne'
  have hη5y := (etaR251_pos (5*y) (by positivity : 0 < 5*y)).ne'
  have hK : (etaR251 y^2 / etaR251 (5*y)^2) *
      (etaR251 z^2 / etaR251 (5*z)^2) = 5 := by
    rw [hη1,hη5]
    field_simp [hy.ne',hηy,hη5y] <;> ring
  rw [defect_eta y hy,defect_eta z hz,← mul_pow,hK]
  norm_num

/-- Algebraic machinery for Entry 3.2.9 Fricke product. -/
private theorem fricke_algebra (X Y A B : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B)
    (hAX : 1/X-X-11=A) (hBY : 1/Y-Y-11=B)
    (hAB : A*B=125) :
    (((Real.sqrt 5+1)/2)^5+X)*(((Real.sqrt 5+1)/2)^5+Y) =
      5*Real.sqrt 5*((Real.sqrt 5+1)/2)^5 := by
  let s := Real.sqrt 5
  let c := ((s+1)/2)^5
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc : c=(11+5*s)/2 := by
    dsimp [c]
    linear_combination ((s^3+5*s^2+15*s+35)/32)*hs
  have hc0 : 0 < c := by rw [hc]; linarith only [hs0]
  have hpoly : c^2-11*c-1=0 := by
    rw [hc]
    linear_combination (25/4)*hs
  have hcstr : c^2+1=5*s*c := by
    rw [hc]
    linear_combination -(25/4)*hs
  have hc11 : 11 < c := by
    by_contra! he
    have hm := mul_nonpos_of_nonneg_of_nonpos hc0.le (sub_nonpos.mpr he)
    nlinarith only [hm,hpoly]
  have hAX' : X*A=1-X^2-11*X := by
    rw [← hAX]
    field_simp [hX.ne'] <;> ring
  have hBY' : Y*B=1-Y^2-11*Y := by
    rw [← hBY]
    field_simp [hY.ne'] <;> ring
  have hX1 : X < 1 := by
    by_contra! h
    have hm := mul_pos hX hA
    linarith only [hAX',hm,h,sq_nonneg X]
  have hY1 : Y < 1 := by
    by_contra! h
    have hm := mul_pos hY hB
    linarith only [hBY',hm,h,sq_nonneg Y]
  have hp : X*Y < 1 := calc
    X*Y < 1*Y := mul_lt_mul_of_pos_right hX1 hY
    _ < 1 := by simpa using hY1
  have hprod : (1-X^2-11*X)*(1-Y^2-11*Y)=125*X*Y := by
    rw [← hAX',← hBY']
    calc
      _=(A*B)*(X*Y) := by ring
      _=_ := by rw [hAB]; ring
  have hfac :
      (X*Y-1+c*(X+Y))*(X*Y-1+(11-c)*(X+Y))=0 := by
    linear_combination hprod - (X+Y)^2*hpoly
  have hn : (11-c)*(X+Y) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hc11) (add_pos hX hY)
  have hright : X*Y-1+(11-c)*(X+Y) < 0 := by linarith only [hp,hn]
  have hleft := (mul_eq_zero.mp hfac).resolve_right (ne_of_lt hright)
  change (c+X)*(c+Y)=5*s*c
  nlinarith only [hleft,hcstr]

end RNotes.PartI.Chapter03.RRRealQuinticConsequences


