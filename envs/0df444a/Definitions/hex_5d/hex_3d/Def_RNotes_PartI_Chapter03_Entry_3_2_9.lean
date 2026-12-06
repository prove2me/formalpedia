-- Prove2me | Definitions.hex_5d.hex_3d.Def_RNotes_PartI_Chapter03_Entry_3_2_9
-- name    : RNotes_PartI_Chapter03_Entry_3_2_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:08:34.794854+00:00
-- url     : https://prove2.me/theorems/5d3dac7b-d31b-5292-a71f-89d78fc626e9
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_9
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_9 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.9

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 91
(one-based PDF page 101); lost notebook p. 364.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.09-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.9 (p. 364). If αβ = π²/5, then
        ( ((√5 + 1)/2)⁵ + R⁵(e^{−2α}) ) ( ((√5 + 1)/2)⁵ + R⁵(e^{−2β}) )
          = 5√5 ((√5 + 1)/2)⁵.                                   (3.2.10)

`α, β > 0` is implicit (needed for `|e^{−2α}|, |e^{−2β}| < 1`; the proof on
p. 91 uses `q → 0+`).  `R` is the real Rogers--Ramanujan continued fraction of
`RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits): residuals ≤ 3e-39 at
`α = −log(q)/2` for `q = 0.3, 0.07, 0.6`, `β = π²/(5α)`.  Verdict: TRUE.

Proof: Via the Fricke product identity for the defect and algebraic elimination.
Uses RRRealQuinticConsequences.fricke_algebra.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_9

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter03.RRRealQuinticConsequences

/-- Entry 3.2.9, (3.2.10). -/
theorem entry_3_2_9 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = Real.pi ^ 2 / 5) :
    (((Real.sqrt 5 + 1) / 2) ^ 5 + R (Real.exp (-2 * α)) ^ 5) *
        (((Real.sqrt 5 + 1) / 2) ^ 5 + R (Real.exp (-2 * β)) ^ 5) =
      5 * Real.sqrt 5 * ((Real.sqrt 5 + 1) / 2) ^ 5 := by
  let y := α/Real.pi
  let z := β/Real.pi
  have hy : 0 < y := div_pos hα Real.pi_pos
  have hz : 0 < z := div_pos hβ Real.pi_pos
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hyz : y*z=1/5 := by
    dsimp [y,z]
    field_simp [hπ]
    nlinarith only [hαβ]
  have hyq : Entry_2_5_1.nome251 y=Real.exp (-2*α) := by
    unfold Entry_2_5_1.nome251
    congr 1
    dsimp [y]
    field_simp [hπ] <;> ring
  have hzq : Entry_2_5_1.nome251 z=Real.exp (-2*β) := by
    unfold Entry_2_5_1.nome251
    congr 1
    dsimp [z]
    field_simp [hπ] <;> ring
  rw [← hyq,← hzq]
  have hy0 := Entry_2_5_1.nome251_pos y
  have hz0 := Entry_2_5_1.nome251_pos z
  have hy1 := Entry_2_5_1.nome251_lt_one y hy
  have hz1 := Entry_2_5_1.nome251_lt_one z hz
  have fricke_algebra_local (X Y A B : ℝ)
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
  exact fricke_algebra_local _ _ (defect (Entry_2_5_1.nome251 y)) (defect (Entry_2_5_1.nome251 z))
    (pow_pos (T1RRAnalytic.R_pos _ hy0 hy1) 5) (pow_pos (T1RRAnalytic.R_pos _ hz0 hz1) 5)
    (defect_pos _ hy0 hy1) (defect_pos _ hz0 hz1)
    (defect_eq _ hy0 hy1) (defect_eq _ hz0 hz1)
    (defect_fricke y z hy hz hyz)

end RNotes.PartI.Chapter03.Entry_3_2_9


