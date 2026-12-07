-- Prove2me | Definitions.hex_db.hex_b6.Def_RNotes_PartI_Chapter17_Entry_17_2_7
-- name    : RNotes_PartI_Chapter17_Entry_17_2_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:43:12.056422+00:00
-- url     : https://prove2.me/theorems/dbb6ac6b-aa65-56dc-872c-fa7a1dff6e52
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_7
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_7 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic
import Definitions.hex_2e.hex_fa.Def_RNotes_PartI_Chapter03_Entry_3_2_11

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.7

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.7.
The statement is the proposition `RNotes.PartI.Chapter17.e17207` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_7

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter02

private theorem f_eq_real_euler (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    RNotes.PartI.Chapter17.f r = T2Analytic.E r := by
  have h := congrArg Complex.re (T2Analytic.E_cast r hr0 hr1)
  simpa only [Complex.ofReal_re, RNotes.eulerFunction,
    RNotes.PartI.Chapter17.f] using h.symm

private theorem sqrt_ratio (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.sqrt (RNotes.PartI.Chapter17.f r /
      (r * RNotes.PartI.Chapter17.f (r^25))) =
      Real.sqrt (T2Analytic.P r) := by
  change Real.sqrt (RNotes.PartI.Chapter17.f r /
    (r * RNotes.PartI.Chapter17.f (r^25))) =
    Real.sqrt (T2Analytic.E r / (r * T2Analytic.E (r^25)))
  rw [f_eq_real_euler r hr0 hr1,
    f_eq_real_euler (r^25) (pow_pos hr0 _)
      (T2Analytic.pow_lt r hr0 hr1 25 (by decide))]

private theorem eta_poly_of_degree_three (x y a b : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : a = 1/x - 1 - x) (hb : b = 1/y - 1 - y)
    (h : (y-x^3)*(1+x*y^3) = 3*x^2*y^2) :
    a^3*b^3+25*a*b+3*(a+b)*a^2*b^2+15*(a+b)*a*b-a^4-b^4+
      6*(a^3*b+a*b^3)+9*a^2*b^2 = 0 := by
  have hc :
      (a^3*b^3+25*a*b+3*(a+b)*a^2*b^2+15*(a+b)*a*b-a^4-b^4+
        6*(a^3*b+a*b^3)+9*a^2*b^2)*(x^4*y^4) =
        (x^4*y-x^3*y^4-3*x^2*y^2+x-y^3) *
          ((y-x^3)*(1+x*y^3)-3*x^2*y^2) := by
    rw [ha,hb]
    field_simp [hx,hy] <;> ring
  rw [sub_eq_zero.mpr h, mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))

private theorem finish_from_squares (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (u^2)^3*(v^2)^3+25*(u^2)*(v^2)+
      3*(u^2+v^2)*(u^2)^2*(v^2)^2+15*(u^2+v^2)*(u^2)*(v^2)-
      (u^2)^4-(v^2)^4+6*((u^2)^3*(v^2)+(u^2)*(v^2)^3)+
      9*(u^2)^2*(v^2)^2 = 0) :
    (u*v)^2+25/(u*v)^2+3*(u/v+v/u)*(u*v+5/(u*v)) =
      (u/v)^4+(v/u)^4-6*((u/v)^2+(v/u)^2)-9 := by
  have hc :
      ((u*v)^2+25/(u*v)^2+3*(u/v+v/u)*(u*v+5/(u*v))-
        ((u/v)^4+(v/u)^4-6*((u/v)^2+(v/u)^2)-9))*(u^4*v^4) =
        (u^2)^3*(v^2)^3+25*(u^2)*(v^2)+
          3*(u^2+v^2)*(u^2)^2*(v^2)^2+15*(u^2+v^2)*(u^2)*(v^2)-
          (u^2)^4-(v^2)^4+6*((u^2)^3*(v^2)+(u^2)*(v^2)^3)+
          9*(u^2)^2*(v^2)^2 := by
    field_simp [hu,hv] <;> ring
  rw [h] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)))


/-- Entry 17.2.7: `e17207` holds for all parameters. -/
theorem entry_17_2_7 (q : ℝ) : RNotes.PartI.Chapter17.e17207 q := by
  unfold RNotes.PartI.Chapter17.e17207
  intro hq
  rcases (show 0 < q ∧ q < 1 from hq) with ⟨hq0,hq1⟩
  let t : ℝ := q^((1:ℝ)/5)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hq0 _
  have ht1 : t < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have ht5 : t^5 = q := T2Analytic.fifth_root q hq0
  have ht3 : t^3 = q^((3:ℝ)/5) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have ht25 : t^25 = q^5 := by
    calc
      t^25 = (t^5)^5 := by ring
      _ = q^5 := by rw [ht5]
  have ht75 : (t^3)^25 = q^15 := by
    calc
      (t^3)^25 = (t^5)^15 := by ring
      _ = q^15 := by rw [ht5]
  have ht30 : 0 < t^3 := pow_pos ht0 _
  have ht31 : t^3 < 1 := T2Analytic.pow_lt t ht0 ht1 3 (by decide)
  have hq30 : 0 < q^3 := pow_pos hq0 _
  have hq31 : q^3 < 1 := T2Analytic.pow_lt q hq0 hq1 3 (by decide)
  let u := set2u q
  let v := set2v q 3
  change (u*v)^2+25/(u*v)^2+3*(u/v+v/u)*(u*v+5/(u*v)) =
    (u/v)^4+(v/u)^4-6*((u/v)^2+(v/u)^2)-9
  have hu_eq : u = Real.sqrt (T2Analytic.P t) := by
    change Real.sqrt (RNotes.PartI.Chapter17.f t /
      (t * RNotes.PartI.Chapter17.f (q^5))) = _
    rw [← ht25]
    exact sqrt_ratio t ht0 ht1
  have hv_eq : v = Real.sqrt (T2Analytic.P (t^3)) := by
    change Real.sqrt
      (RNotes.PartI.Chapter17.f (q^((3:ℝ)/5)) /
        (q^((3:ℝ)/5) * RNotes.PartI.Chapter17.f (q^15))) = _
    rw [← ht3, ← ht75]
    exact sqrt_ratio (t^3) ht30 ht31
  have hP0 := T2Analytic.P_pos t ht0 ht1
  have hQ0 := T2Analytic.P_pos (t^3) ht30 ht31
  have hu0 : 0 < u := by
    rw [hu_eq]
    exact Real.sqrt_pos.2 hP0
  have hv0 : 0 < v := by
    rw [hv_eq]
    exact Real.sqrt_pos.2 hQ0
  have hu_sq : u^2 = T2Analytic.P t := by
    rw [hu_eq, Real.sq_sqrt hP0.le]
  have hv_sq : v^2 = T2Analytic.P (t^3) := by
    rw [hv_eq, Real.sq_sqrt hQ0.le]
  let x : ℝ := RNotes.PartI.Chapter02.R q
  let y : ℝ := RNotes.PartI.Chapter02.R (q^3)
  have hx0 : 0 < x := T2Analytic.R_pos q hq0 hq1
  have hy0 : 0 < y := T2Analytic.R_pos (q^3) hq30 hq31
  have hdeg : (y-x^3)*(1+x*y^3) = 3*x^2*y^2 :=
    RNotes.PartI.Chapter03.Entry_3_2_11.entry_3_2_11 q hq0 hq1
  have hP : T2Analytic.P t = 1/x-1-x := by
    have h := T2Analytic.first_power t ht0 ht1
    rw [ht5] at h
    exact h
  have ht305 : (t^3)^5 = q^3 := by
    calc
      (t^3)^5 = (t^5)^3 := by ring
      _ = q^3 := by rw [ht5]
  have hQ : T2Analytic.P (t^3) = 1/y-1-y := by
    have h := T2Analytic.first_power (t^3) ht30 ht31
    rw [ht305] at h
    exact h
  apply finish_from_squares u v hu0.ne' hv0.ne'
  rw [hu_sq,hv_sq]
  exact eta_poly_of_degree_three x y _ _ hx0.ne' hy0.ne' hP hQ hdeg

end RNotes.PartI.Chapter17.Entry_17_2_7


