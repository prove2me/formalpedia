-- Prove2me | Definitions.hex_9b.hex_2c.Def_RNotes_PartI_Chapter03_Entry_3_2_14
-- name    : RNotes_PartI_Chapter03_Entry_3_2_14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:02:42.038987+00:00
-- url     : https://prove2.me/theorems/9b2c45e8-3d77-5a22-9af2-6bc0e1ff9ce8
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_14
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_14` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_14 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.14

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 93
(one-based PDF page 103); lost notebook p. 365.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.14-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.14 (p. 365). Let
        u := q^{1/5}/(1 + q/(1 + q²/(1 + q³/(1 + ⋯))))
    and
        v := q/(1 + q⁵/(1 + q¹⁰/(1 + q¹⁵/(1 + ⋯)))).
    Then
        u⁵ = v (1 − 2v + 4v² − 3v³ + v⁴)/(1 + 3v + 4v² + 2v³ + v⁴).

So `u = R(q)` and `v = R(q⁵)` (`(q⁵)^{1/5} = q`).  Domain: real `0 < q < 1`;
`R` from `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits): residual ≤ 4.3e-42 at `q = 0.3, 0.07, 0.6`.
Verdict: TRUE.

Proof: Via the defect telescoping identity and the polynomial relation
between R(q)^5 and R(q^5). Uses RRRealQuinticConsequences.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_14

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open RNotes.PartI.Chapter03.RRRealQuinticConsequences

/-- Entry 3.2.14. -/
theorem entry_3_2_14 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let u := R q
    let v := R (q ^ 5)
    u ^ 5 = v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) /
      (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) := by
  let z := R (q^5)
  let N := 1-2*z+4*z^2-3*z^3+z^4
  let B := 1+3*z+4*z^2+2*z^3+z^4
  let T := 1-z-z^2
  let P := T2Analytic.P q
  let w := z*N/B
  change (R q)^5=w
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
  have hz1 : z < 1 := by
    by_contra! h
    dsimp [T] at hT
    linarith only [hT,h,sq_nonneg z]
  have hN : 0 < N := by
    have he : N=(1-z)^2+z^2*(z^2+3*(1-z)) := by dsimp [N]; ring
    rw [he]
    have hleft : 0 < (1-z)^2 := pow_pos (sub_pos.mpr hz1) _
    have hright : 0 ≤ z^2*(z^2+3*(1-z)) :=
      mul_nonneg (sq_nonneg z)
        (add_nonneg (sq_nonneg z)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sub_nonneg.mpr hz1.le)))
    linarith only [hleft,hright]
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : defect (q^5)*z^5=T*N*B := by
    have he := defect_eq (q^5) h50 h51
    change 1/z^5-z^5-11=defect (q^5) at he
    rw [← he]
    calc
      _ = 1-11*z^5-z^10 := by field_simp [hz.ne'] <;> ring
      _ = T*N*B := by dsimp [T,N,B]; ring
  have hAB : defect q*defect (q^5)=P^6 := defect_mul q hq0 hq1
  have hAT : (defect q*(z*N*B)-T^5)*T=0 := by
    calc
      _ = defect q*(defect (q^5)*z^5)*z-(P*z)^6 := by
        rw [hb,hpz]
        ring
      _ = 0 := by rw [mul_pow,← hAB]; ring
  have hA : defect q*(z*N*B)=T^5 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hAT).resolve_right hT.ne')
  have hw : 0 < w := div_pos (mul_pos hz hN) hB
  have hwdef : 1/w-w-11=defect q := by
    calc
      _ = (B^2-z^2*N^2-11*z*N*B)/(z*N*B) := by
        dsimp [w]
        field_simp [hz.ne',hN.ne',hB.ne'] <;> ring
      _ = T^5/(z*N*B) := by
        congr 1
        dsimp [N,B,T]
        ring
      _ = defect q :=
        (div_eq_iff (mul_ne_zero (mul_ne_zero hz.ne' hN.ne') hB.ne')).2 hA.symm
  apply T1RRAlgebra.invsub_injective (pow_pos (R_pos q hq0 hq1) 5) hw
  linarith only [defect_eq q hq0 hq1,hwdef]

end RNotes.PartI.Chapter03.Entry_3_2_14


