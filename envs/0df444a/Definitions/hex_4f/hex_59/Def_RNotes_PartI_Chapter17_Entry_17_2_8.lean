-- Prove2me | Definitions.hex_4f.hex_59.Def_RNotes_PartI_Chapter17_Entry_17_2_8
-- name    : RNotes_PartI_Chapter17_Entry_17_2_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:44:33.129706+00:00
-- url     : https://prove2.me/theorems/4f597bd4-1ee6-5675-add5-6aa2c4bab62e
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_8
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_8 of the rnote repository at 70aab5fc.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.8

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.8.
The statement is the proposition `RNotes.PartI.Chapter17.e17208` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_8

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter02 (qPochR)

private theorem f_eq_euler251 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    RNotes.PartI.Chapter17.f x =
      RNotes.PartI.Chapter02.Entry_2_5_1.E251 x := by
  have hab : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hab)
  simpa only [Complex.ofReal_re, RNotes.PartI.Chapter17.f,
    RNotes.PartI.Chapter02.Entry_2_5_1.E251] using h.symm

private theorem cleared_identity (q X Y Z W : ℝ)
    (hq : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (hW : W ≠ 0)
    (hA : Z*(X^4*W^2-Y^2*Z^4) = -4*q*X*Y*W^5)
    (hE : X^4*Y^4*Z^2*W^2-Y^6*Z^6-q*X^6*W^6+
      5*q*X^2*Y^2*Z^4*W^4 = 0) :
    X^5*Y*Z^5*W+4*q*X*Y^5*Z*W^5-Y^6*Z^6+q*X^6*W^6 = 0 := by
  have hCmul : (q*X*W^4) *
      (X*(X^4*W^2-5*Y^2*Z^4)+4*Y^5*Z*W) = 0 := by
    linear_combination Y^4*Z*hA - hE
  have hC : X*(X^4*W^2-5*Y^2*Z^4)+4*Y^5*Z*W = 0 :=
    (mul_eq_zero.mp hCmul).resolve_left
      (mul_ne_zero (mul_ne_zero hq hX) (pow_ne_zero _ hW))
  have hSmul : (4*Y)*(X*Y*Z^5+q*X^2*W^5-Y^4*Z^2*W) = 0 := by
    linear_combination X*hA - Z*hC
  have hS : X*Y*Z^5+q*X^2*W^5-Y^4*Z^2*W = 0 :=
    (mul_eq_zero.mp hSmul).resolve_left
      (mul_ne_zero (by norm_num) hY)
  linear_combination Y^4*Z*hA + X^4*W*hS

private theorem ratio_identity (q r X Y Z W u v : ℝ)
    (hr : r ≠ 0) (hY : Y ≠ 0) (hW : W ≠ 0)
    (hr24 : r^24 = q)
    (hu : u = X/(r*Y)) (hv : v = Z/(r^5*W))
    (hD : X^5*Y*Z^5*W+4*q*X*Y^5*Z*W^5-Y^6*Z^6+q*X^6*W^6 = 0) :
    u^5*v^5+4*u*v-v^6+u^6 = 0 := by
  have hc : (u^5*v^5+4*u*v-v^6+u^6)*(r^30*Y^6*W^6) =
      X^5*Y*Z^5*W+4*r^24*X*Y^5*Z*W^5-Y^6*Z^6+r^24*X^6*W^6 := by
    rw [hu,hv]
    field_simp [hr,hY,hW] <;> ring
  rw [hr24,hD] at hc
  exact (mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hY))
      (pow_ne_zero _ hW))

private theorem finish_identity (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u^5*v^5+4*u*v-v^6+u^6 = 0) :
    (u*v)^2+(2/(u*v))^2=(v/u)^3-(u/v)^3 := by
  have hc : ((u*v)^2+(2/(u*v))^2-((v/u)^3-(u/v)^3))*(u^3*v^3) =
      u^5*v^5+4*u*v-v^6+u^6 := by
    field_simp [hu,hv] <;> ring
  rw [h] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)))

/-- Entry 17.2.8: `e17208` holds for all parameters. -/
theorem entry_17_2_8 (q : ℝ) : RNotes.PartI.Chapter17.e17208 q := by
  unfold RNotes.PartI.Chapter17.e17208
  intro hq
  rcases (show 0 < q ∧ q < 1 from hq) with ⟨hq0,hq1⟩
  let r : ℝ := q^((1:ℝ)/24)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr24 : r^24 = q := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr5 : r^5 = q^((5:ℝ)/24) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq51 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq101 : q^10 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  let X := RNotes.PartI.Chapter02.Entry_2_5_1.E251 q
  let Y := RNotes.PartI.Chapter02.Entry_2_5_1.E251 (q^2)
  let Z := RNotes.PartI.Chapter02.Entry_2_5_1.E251 (q^5)
  let W := RNotes.PartI.Chapter02.Entry_2_5_1.E251 (q^10)
  have hX : X ≠ 0 :=
    (RNotes.PartI.Chapter02.Entry_2_5_1.E251_pos q hq0 hq1).ne'
  have hY : Y ≠ 0 :=
    (RNotes.PartI.Chapter02.Entry_2_5_1.E251_pos (q^2)
      (pow_pos hq0 _) hq21).ne'
  have hZ : Z ≠ 0 :=
    (RNotes.PartI.Chapter02.Entry_2_5_1.E251_pos (q^5)
      (pow_pos hq0 _) hq51).ne'
  have hW : W ≠ 0 :=
    (RNotes.PartI.Chapter02.Entry_2_5_1.E251_pos (q^10)
      (pow_pos hq0 _) hq101).ne'
  have hA : Z*(X^4*W^2-Y^2*Z^4) = -4*q*X*Y*W^5 :=
    RNotes.PartI.Chapter02.Euler251Products.euler_A q hq0 hq1
  have hE : X^4*Y^4*Z^2*W^2-Y^6*Z^6-q*X^6*W^6+
      5*q*X^2*Y^2*Z^4*W^4 = 0 :=
    RNotes.PartI.Chapter02.Entry_2_5_1.eulerIdentity251 q hq0 hq1
  have hD := cleared_identity q X Y Z W hq0.ne' hX hY hW hA hE
  let u := set3u q 2
  let v := set3v q 2
  change (u*v)^2+(2/(u*v))^2=(v/u)^3-(u/v)^3
  have hu : u = X/(r*Y) := by
    calc
      u = RNotes.PartI.Chapter17.f q /
          (q^((1:ℝ)/24)*RNotes.PartI.Chapter17.f (q^2)) := by
        norm_num [u,set3u,rp]
      _ = X/(r*Y) := by
        rw [f_eq_euler251 q hq0 hq1,
          f_eq_euler251 (q^2) (pow_pos hq0 _) hq21]
  have hv : v = Z/(r^5*W) := by
    calc
      v = RNotes.PartI.Chapter17.f (q^5) /
          (q^((5:ℝ)/24)*RNotes.PartI.Chapter17.f (q^10)) := by
        norm_num [v,set3v,rp]
      _ = Z/(r^5*W) := by
        rw [← hr5, f_eq_euler251 (q^5) (pow_pos hq0 _) hq51,
          f_eq_euler251 (q^10) (pow_pos hq0 _) hq101]
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero hX (mul_ne_zero hr0.ne' hY)
  have hv0 : v ≠ 0 := by
    rw [hv]
    exact div_ne_zero hZ (mul_ne_zero (pow_ne_zero _ hr0.ne') hW)
  exact finish_identity u v hu0 hv0
    (ratio_identity q r X Y Z W u v hr0.ne' hY hW hr24 hu hv hD)

end RNotes.PartI.Chapter17.Entry_17_2_8


