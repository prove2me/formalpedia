-- Prove2me | Definitions.hex_0b.hex_75.Def_RNotes_PartI_Chapter17_Entry_17_2_4
-- name    : RNotes_PartI_Chapter17_Entry_17_2_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:01:00.142886+00:00
-- url     : https://prove2.me/theorems/0b75d524-5246-5656-8945-0657a47691ac
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_4
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_4 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.4.
The statement is the proposition `RNotes.PartI.Chapter17.e17204` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_4

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter02.T1RRAnalytic (E E_pos poch_cast R_pos)
open RNotes.PartI.Chapter03.RRRealQuinticConsequences
  (defect defect_eq L inv5_poly)

private theorem f_eq_E (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    f x = E x := by
  have h := poch_cast x x (by simpa [abs_of_pos h0] using h1)
  have hr := congrArg Complex.re h
  simpa only [f, Complex.ofReal_re] using hr.symm

/-- Entry 17.2.4: `e17204` holds for all parameters. -/
theorem entry_17_2_4 (q : ℝ) : RNotes.PartI.Chapter17.e17204 q := by
  intro hq
  have h0 : 0 < q := hq.1
  have h1 : q < 1 := hq.2
  have h50 : 0 < q^5 := pow_pos h0 5
  have h51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h250 : 0 < q^25 := pow_pos h0 25
  have h251 : q^25 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hE0 := E_pos q h0 h1
  have hE5 := E_pos (q^5) h50 h51
  have hE25 := E_pos (q^25) h250 h251
  let u := set1u q
  let v := set1v q 5
  have hU : u = E q/(q^((1:ℝ)/6)*E (q^5)) := by
    change set1u q = _
    unfold set1u rp
    rw [f_eq_E q h0 h1, f_eq_E (q^5) h50 h51] <;> rfl
  have hV : v = E (q^5)/(q^((5:ℝ)/6)*E (q^25)) := by
    change set1v q 5 = _
    unfold set1v rp
    norm_num only [Nat.cast_ofNat, show (5:ℕ)*5 = 25 by decide]
    rw [f_eq_E (q^5) h50 h51, f_eq_E (q^25) h250 h251] <;> rfl
  have hr1 : 0 < q^((1:ℝ)/6) := Real.rpow_pos_of_pos h0 _
  have hr5 : 0 < q^((5:ℝ)/6) := Real.rpow_pos_of_pos h0 _
  have hu : 0 < u := by
    rw [hU]
    exact div_pos hE0 (mul_pos hr1 hE5)
  have hv : 0 < v := by
    rw [hV]
    exact div_pos hE5 (mul_pos hr5 hE25)
  have hroot : q^((1:ℝ)/6)*q^((5:ℝ)/6) = q := by
    rw [← Real.rpow_add h0,
      show (1:ℝ)/6+5/6 = 1 by norm_num, Real.rpow_one]
  have hroot6 : (q^((5:ℝ)/6))^6 = q^5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num [Real.rpow_natCast]
  have hP : u*v = RNotes.PartI.Chapter02.T2Analytic.P q := by
    rw [hU,hV]
    unfold RNotes.PartI.Chapter02.T2Analytic.P
    change E q/(q^((1:ℝ)/6)*E (q^5)) *
        (E (q^5)/(q^((5:ℝ)/6)*E (q^25))) = E q/(q*E (q^25))
    calc
      _ = E q/((q^((1:ℝ)/6)*q^((5:ℝ)/6))*E (q^25)) := by
        field_simp [hr1.ne',hr5.ne',hE5.ne',hE25.ne'] <;> ring
      _ = _ := by rw [hroot]
  have hv6 : v^6 = defect (q^5) := by
    rw [hV, div_pow, mul_pow, hroot6]
    unfold defect
    rw [show (q^5)^5 = q^25 by ring]
  let z := RNotes.PartI.Chapter02.R (q^5)
  have hz : 0 < z := R_pos (q^5) h50 h51
  have hFirst : RNotes.PartI.Chapter02.T2Analytic.P q = 1/z-1-z :=
    RNotes.PartI.Chapter02.T2Analytic.first_power q h0 h1
  have hL : L (u*v) = v^6 := by
    rw [hP, hFirst, ← inv5_poly z hz.ne']
    exact (defect_eq (q^5) h50 h51).trans hv6.symm
  change (u*v)^2+(5/(u*v))^2+5*(u*v+5/(u*v))+15 = (v/u)^3
  calc
    _ = L (u*v)/(u*v)^3 := by
      unfold L
      field_simp [hu.ne',hv.ne'] <;> ring
    _ = v^6/(u*v)^3 := by rw [hL]
    _ = (v/u)^3 := by
      field_simp [hu.ne',hv.ne'] <;> ring

end RNotes.PartI.Chapter17.Entry_17_2_4


