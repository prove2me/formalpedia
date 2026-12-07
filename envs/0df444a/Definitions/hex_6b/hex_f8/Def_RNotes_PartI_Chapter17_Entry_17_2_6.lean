-- Prove2me | Definitions.hex_6b.hex_f8.Def_RNotes_PartI_Chapter17_Entry_17_2_6
-- name    : RNotes_PartI_Chapter17_Entry_17_2_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:43:14.667197+00:00
-- url     : https://prove2.me/theorems/6bf81380-b169-5c9f-8320-c1d024067cca
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_6
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_6 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.6

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.6.
The statement is the proposition `RNotes.PartI.Chapter17.e17206` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_6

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

private theorem eta_poly_of_degree_two (x y a b : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : a = 1/x - 1 - x) (hb : b = 1/y - 1 - y)
    (h : y - x^2 = x*y^2*(y+x^2)) :
    a^3+b^3-a^2*b^2-5*a*b-2*a^2*b-2*a*b^2 = 0 := by
  have hc :
      (a^3+b^3-a^2*b^2-5*a*b-2*a^2*b-2*a*b^2)*(x^3*y^3) =
        (x^3*y+x^2*y^3-x+y^2)*(y-x^2-x*y^2*(y+x^2)) := by
    rw [ha,hb]
    field_simp [hx,hy] <;> ring
  rw [sub_eq_zero.mpr h, mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))

private theorem finish_from_squares (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (u^2)^3+(v^2)^3-(u^2)^2*(v^2)^2-5*(u^2)*(v^2)-
      2*(u^2)^2*(v^2)-2*(u^2)*(v^2)^2 = 0) :
    u*v+5/(u*v)=(u/v)^3+(v/u)^3-2*(u/v+v/u) := by
  have hc :
      (u*v+5/(u*v)-((u/v)^3+(v/u)^3-2*(u/v+v/u)))*(u^3*v^3) =
        -((u^2)^3+(v^2)^3-(u^2)^2*(v^2)^2-5*(u^2)*(v^2)-
          2*(u^2)^2*(v^2)-2*(u^2)*(v^2)^2) := by
    field_simp [hu,hv] <;> ring
  rw [h,neg_zero] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)))

/-- Entry 17.2.6: `e17206` holds for all parameters. -/
theorem entry_17_2_6 (q : ℝ) : RNotes.PartI.Chapter17.e17206 q := by
  unfold RNotes.PartI.Chapter17.e17206
  intro hq
  rcases (show 0 < q ∧ q < 1 from hq) with ⟨hq0,hq1⟩
  let t : ℝ := q^((1:ℝ)/5)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hq0 _
  have ht1 : t < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have ht5 : t^5 = q := T2Analytic.fifth_root q hq0
  have ht2 : t^2 = q^((2:ℝ)/5) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have ht25 : t^25 = q^5 := by
    calc
      t^25 = (t^5)^5 := by ring
      _ = q^5 := by rw [ht5]
  have ht50 : (t^2)^25 = q^10 := by
    calc
      (t^2)^25 = (t^5)^10 := by ring
      _ = q^10 := by rw [ht5]
  have ht20 : 0 < t^2 := pow_pos ht0 _
  have ht21 : t^2 < 1 := T2Analytic.pow_lt t ht0 ht1 2 (by decide)
  have hq20 : 0 < q^2 := pow_pos hq0 _
  have hq21 : q^2 < 1 := T2Analytic.pow_lt q hq0 hq1 2 (by decide)
  let u := set2u q
  let v := set2v q 2
  change u*v+5/(u*v)=(u/v)^3+(v/u)^3-2*(u/v+v/u)
  have hu_eq : u = Real.sqrt (T2Analytic.P t) := by
    change Real.sqrt (RNotes.PartI.Chapter17.f t /
      (t * RNotes.PartI.Chapter17.f (q^5))) = _
    rw [← ht25]
    exact sqrt_ratio t ht0 ht1
  have hv_eq : v = Real.sqrt (T2Analytic.P (t^2)) := by
    change Real.sqrt
      (RNotes.PartI.Chapter17.f (q^((2:ℝ)/5)) /
        (q^((2:ℝ)/5) * RNotes.PartI.Chapter17.f (q^10))) = _
    rw [← ht2, ← ht50]
    exact sqrt_ratio (t^2) ht20 ht21
  have hP0 := T2Analytic.P_pos t ht0 ht1
  have hQ0 := T2Analytic.P_pos (t^2) ht20 ht21
  have hu0 : 0 < u := by
    rw [hu_eq]
    exact Real.sqrt_pos.2 hP0
  have hv0 : 0 < v := by
    rw [hv_eq]
    exact Real.sqrt_pos.2 hQ0
  have hu_sq : u^2 = T2Analytic.P t := by
    rw [hu_eq, Real.sq_sqrt hP0.le]
  have hv_sq : v^2 = T2Analytic.P (t^2) := by
    rw [hv_eq, Real.sq_sqrt hQ0.le]
  let x : ℝ := RNotes.PartI.Chapter02.R q
  let y : ℝ := RNotes.PartI.Chapter02.R (q^2)
  have hx0 : 0 < x := T2Analytic.R_pos q hq0 hq1
  have hy0 : 0 < y := T2Analytic.R_pos (q^2) hq20 hq21
  have hdeg : (y-x^2)/(y+x^2) = x*y^2 :=
    RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q hq0 hq1
  have hden : y+x^2 ≠ 0 := (add_pos_of_pos_of_nonneg hy0 (sq_nonneg x)).ne'
  have hcross : y-x^2=x*y^2*(y+x^2) :=
    (div_eq_iff hden).mp hdeg
  have hP : T2Analytic.P t = 1/x-1-x := by
    have h := T2Analytic.first_power t ht0 ht1
    rw [ht5] at h
    exact h
  have ht205 : (t^2)^5 = q^2 := by
    calc
      (t^2)^5 = (t^5)^2 := by ring
      _ = q^2 := by rw [ht5]
  have hQ : T2Analytic.P (t^2) = 1/y-1-y := by
    have h := T2Analytic.first_power (t^2) ht20 ht21
    rw [ht205] at h
    exact h
  apply finish_from_squares u v hu0.ne' hv0.ne'
  rw [hu_sq,hv_sq]
  exact eta_poly_of_degree_two x y _ _ hx0.ne' hy0.ne' hP hQ hcross

end RNotes.PartI.Chapter17.Entry_17_2_6


