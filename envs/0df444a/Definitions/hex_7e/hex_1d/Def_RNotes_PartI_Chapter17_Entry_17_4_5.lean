-- Prove2me | Definitions.hex_7e.hex_1d.Def_RNotes_PartI_Chapter17_Entry_17_4_5
-- name    : RNotes_PartI_Chapter17_Entry_17_4_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:15:29.845627+00:00
-- url     : https://prove2.me/theorems/7e1d0892-07f0-5ace-b7a6-b53d9e1d37e9
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_4_5
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_4_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_4_5 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_e6.hex_e3.Def_RNotes_PartI_Chapter17_Entry_17_3_20

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.4.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.4.5.
The statement is the proposition `RNotes.PartI.Chapter17.e17405` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_4_5

open RNotes RNotes.PartI.Chapter17

/-- Entry 17.4.5: `e17405` holds for all parameters. -/
theorem entry_17_4_5 (a b:ℝ) : RNotes.PartI.Chapter17.e17405 a b := by
  unfold e17405
  intro hdeg
  have h17 := RNotes.PartI.Chapter17.Entry_17_3_20.entry_17_3_20 a b hdeg
  rcases hdeg with ⟨ha, ha1, hb, hb1, _⟩
  have hab : 0 < a*b := mul_pos ha hb
  have hcomp : 0 < (1-a)*(1-b) :=
    mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)
  have hquarter (x : ℝ) (hx : 0 ≤ x) :
      rp x (1/4) = (rp x (1/8))^2 := by
    unfold rp
    first | exact (Real.rpow_mul_natCast hx ((1 : ℝ)/8) 2)
          | (have hsimpa_aux := (Real.rpow_mul_natCast hx ((1 : ℝ)/8) 2); simp only [show ((1 : ℝ)/8) * ((2 : ℕ) : ℝ) = (1 : ℝ)/4 by norm_num] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (Real.rpow_mul_natCast hx ((1 : ℝ)/8) 2); simp only [show ((1 : ℝ)/8) * ((2 : ℕ) : ℝ) = (1 : ℝ)/4 by norm_num] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [show ((1 : ℝ)/8) * ((2 : ℕ) : ℝ) = (1 : ℝ)/4 by norm_num] using (Real.rpow_mul_natCast hx ((1 : ℝ)/8) 2)
  have hA : rp (a*b) (1/4) = A a b^2 := hquarter _ hab.le
  have hB : rp ((1-a)*(1-b)) (1/4) = B a b^2 := hquarter _ hcomp.le
  have hC : C a b = A a b * B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b) = (a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow hab.le hcomp.le
  let p := a*b*(1-a)*(1-b)
  let e := rp 2 (2/3)*rp p (1/24)
  have hp : 0 < p := by
    dsimp only [p]
    exact mul_pos (mul_pos hab (sub_pos.mpr ha1)) (sub_pos.mpr hb1)
  have he0 : 0 < e := by
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
      (Real.rpow_pos_of_pos hp _)
  have hRpos : 0 < R a b := by
    unfold R C rp
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)
  have hecube : e^3 = R a b := by
    change ((2 : ℝ)^((2 : ℝ)/3)*p^((1 : ℝ)/24))^3 =
      4*p^((1 : ℝ)/8)
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℝ)/3) 3,
      ← Real.rpow_mul_natCast hp.le ((1 : ℝ)/24) 3,
      show (2 : ℝ)/3*((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ)/24*((3 : ℕ) : ℝ) = 1/8 by norm_num,
      Real.rpow_natCast] <;> norm_num
  have hr0 : 0 < rp (R a b) (1/3) := Real.rpow_pos_of_pos hRpos _
  have hrcube : (rp (R a b) (1/3))^3 = R a b := by
    unfold rp
    first | exact (Real.rpow_inv_natCast_pow (n := 3) hRpos.le (by decide))
          | (have hsimpa_aux := (Real.rpow_inv_natCast_pow (n := 3) hRpos.le (by decide)); simp only [one_div, Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (Real.rpow_inv_natCast_pow (n := 3) hRpos.le (by decide)); simp only [one_div, Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [one_div, Nat.cast_ofNat] using (Real.rpow_inv_natCast_pow (n := 3) hRpos.le (by decide))
  have heq : e = rp (R a b) (1/3) := by
    have hf : (e - rp (R a b) (1/3)) *
        (e^2 + e*rp (R a b) (1/3) + (rp (R a b) (1/3))^2) = 0 := by
      linear_combination hecube - hrcube
    have hpos : 0 < e^2 + e*rp (R a b) (1/3) + (rp (R a b) (1/3))^2 := by
      positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hpos.ne')
  change S a b = 1 + rp (a*b) (1/4) + rp ((1-a)*(1-b)) (1/4) -
    A a b - B a b + C a b + e*(A a b+B a b-1) at h17
  rw [hA, hB, heq] at h17
  unfold P Q
  rw [h17, hC]
  ring

end RNotes.PartI.Chapter17.Entry_17_4_5


