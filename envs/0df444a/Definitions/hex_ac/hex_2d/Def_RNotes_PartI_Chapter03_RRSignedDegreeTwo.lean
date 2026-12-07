-- Prove2me | Definitions.hex_ac.hex_2d.Def_RNotes_PartI_Chapter03_RRSignedDegreeTwo
-- name    : RNotes_PartI_Chapter03_RRSignedDegreeTwo
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:44:03.601753+00:00
-- url     : https://prove2.me/theorems/ac2dcb86-884f-5d81-aede-7f74ef2ec560
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRSignedDegreeTwo
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRSignedDegreeTwo` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRSignedDegreeTwo of the rnote repository at 10f18208.

import Definitions.hex_58.hex_85.Def_RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
import Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Signed degree-two polynomial for Entry 3.2.12

This file provides the infrastructure for proving Entry 3.2.12,
which involves the signed continued fraction S(q).

Key results:
1. latticeR_abs: Real version of the lattice equation
2. signed_cross: The degree-two relation for R(q^2) and S(q)
3. signed_elimination: The polynomial elimination for Entry 3.2.12
-/

namespace RNotes.PartI.Chapter03.RRSignedDegreeTwo

open RNotes
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter03.RRDegreeTwoAnalytic
open RNotes.PartI.Chapter03.RRDegreeTwoLattice

/-- Powers stay in the unit disk. -/
private lemma absPow (q : ℝ) (hq : |q| < 1) (n : ℕ) (hn : n ≠ 0) :
    |q^n| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg q) hq hn

/-- Cast pairR to pairC. -/
lemma pair_cast_abs (q s : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1)
    (N j : ℕ) (hN : N ≠ 0) :
    (pairR q s N j : ℂ) = pairC (q : ℂ) (s : ℂ) N j := by
  unfold pairR pairC
  rw [Complex.ofReal_mul,
    poch_cast _ _ (absPow q hq1 N hN),
    poch_cast _ _ (absPow q hq1 N hN)]
  push_cast
  rfl

/-- Cast eR to eC. -/
lemma e_cast_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1)
    (N : ℕ) (hN : N ≠ 0) :
    (eR q N : ℂ) = eC (q : ℂ) N := by
  unfold eR eC
  rw [poch_cast _ _ (absPow q hq1 N hN)]
  push_cast
  rfl

/-- Positivity of pairR. -/
lemma pair_pos_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1)
    (N j : ℕ) (hj0 : 0 < j) (hjN : j < N) :
    0 < pairR q 1 N j := by
  have hN : N ≠ 0 := by omega
  have hj : j ≠ 0 := hj0.ne'
  have hNj : N-j ≠ 0 := by omega
  unfold pairR
  simp only [one_mul]
  exact mul_pos
    (qPochR_pos _ _ (absPow q hq1 j hj)
      (absPow q hq1 N hN))
    (qPochR_pos _ _ (absPow q hq1 (N-j) hNj)
      (absPow q hq1 N hN))

/-- Positivity of eR. -/
lemma e_pos_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1)
    (N : ℕ) (hN : N ≠ 0) : 0 < eR q N :=
  qPochR_pos _ _ (absPow q hq1 N hN)
    (absPow q hq1 N hN)

/-- Real version of the lattice equation. -/
theorem latticeR_abs (q s : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1)
    (hs : s = 1 ∨ s = -1) :
    eR q 5^2 * pairR q (-s) 5 1 * pairR q s 5 2 =
      eR q 10^2 *
        (pairR q 1 10 3 * pairR q 1 10 4 +
          s*q*pairR q 1 10 1*pairR q 1 10 2) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hqn : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs] using hq1
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)=-1 := by
    rcases hs with h|h <;> subst s <;> norm_num
  apply Complex.ofReal_injective
  push_cast
  rw [e_cast_abs q hq0 hq1 5 (by decide),
      e_cast_abs q hq0 hq1 10 (by decide),
      pair_cast_abs q (-s) hq0 hq1 5 1 (by decide),
      pair_cast_abs q s hq0 hq1 5 2 (by decide),
      pair_cast_abs q 1 hq0 hq1 10 3 (by decide),
      pair_cast_abs q 1 hq0 hq1 10 4 (by decide),
      pair_cast_abs q 1 hq0 hq1 10 1 (by decide),
      pair_cast_abs q 1 hq0 hq1 10 2 (by decide)]
  push_cast
  exact latticeC (q:ℂ) (s:ℂ) hqC hqn hsC

/-- Product identity for pair5. -/
theorem pair5_mul_plus1_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1) :
    pairR q 1 5 1 * pairR q (-1) 5 1 = pairR q 1 10 2 := by
  have h := absPow q hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul, neg_one_mul, pow_one,
    show (5:ℕ)-1=4 by decide, show (10:ℕ)-2=8 by decide]
  calc
    _ = (qPochR q (q^5)*qPochR (-q) (q^5)) *
        (qPochR (q^4) (q^5)*qPochR (-(q^4)) (q^5)) := by ring
    _ = _ := by
      rw [poch_mul_neg q (q^5) h, poch_mul_neg (q^4) (q^5) h]
      norm_num [← pow_mul]

/-- Product identity for pair5. -/
theorem pair5_mul_plus2_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1) :
    pairR q 1 5 2 * pairR q (-1) 5 2 = pairR q 1 10 4 := by
  have h := absPow q hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul, neg_one_mul,
    show (5:ℕ)-2=3 by decide, show (10:ℕ)-4=6 by decide]
  calc
    _ = (qPochR (q^2) (q^5)*qPochR (-(q^2)) (q^5)) *
        (qPochR (q^3) (q^5)*qPochR (-(q^3)) (q^5)) := by ring
    _ = _ := by
      rw [poch_mul_neg (q^2) (q^5) h, poch_mul_neg (q^3) (q^5) h]
      norm_num [← pow_mul]

/-- Split identity for pair5. -/
theorem pair5_split1_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1) :
    pairR q 1 5 1 = pairR q 1 10 1 * pairR q 1 10 4 := by
  have h := absPow q hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul,pow_one,
    show (5:ℕ)-1=4 by decide,show (10:ℕ)-1=9 by decide,
    show (10:ℕ)-4=6 by decide]
  rw [poch_even_odd q (q^5) h, poch_even_odd (q^4) (q^5) h]
  rw [show (q^5)^2=q^10 by ring,
    show q*q^5=q^6 by ring,show q^4*q^5=q^9 by ring]
  ring

/-- Split identity for pair5. -/
theorem pair5_split2_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1) :
    pairR q 1 5 2 = pairR q 1 10 2 * pairR q 1 10 3 := by
  have h := absPow q hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul,
    show (5:ℕ)-2=3 by decide,show (10:ℕ)-2=8 by decide,
    show (10:ℕ)-3=7 by decide]
  rw [poch_even_odd (q^2) (q^5) h, poch_even_odd (q^3) (q^5) h]
  rw [show (q^5)^2=q^10 by ring,
    show q^2*q^5=q^7 by ring,show q^3*q^5=q^8 by ring]
  ring

/-- Cleared certificate for the real case. -/
theorem real_cleared_certificate_abs (q : ℝ) (hq0 : q ≠ 0) (hq1 : |q| < 1) :
    let A := pairR q 1 5 1
    let B := pairR q 1 5 2
    let C := pairR q 1 10 2
    let D := pairR q 1 10 4
    let E := pairR q 1 10 1
    let F := pairR q 1 10 3
    (F*D-q*E*C)*B^2*C = (F*D+q*E*C)*A^2*D := by
  dsimp only
  have hminus := latticeR_abs q (-1) hq0 hq1 (Or.inr rfl)
  have hplus := latticeR_abs q 1 hq0 hq1 (Or.inl rfl)
  norm_num only [neg_neg,neg_one_mul] at hminus hplus
  apply clearedProductCertificate q
    (pairR q 1 5 1) (pairR q 1 5 2)
    (pairR q 1 10 2) (pairR q 1 10 4)
    (pairR q 1 10 1) (pairR q 1 10 3)
    (pairR q (-1) 5 1) (pairR q (-1) 5 2)
    (eR q 5) (eR q 10)
    (pair_pos_abs q hq0 hq1 5 1 (by decide) (by decide)).ne'
    (pair_pos_abs q hq0 hq1 5 2 (by decide) (by decide)).ne'
    (e_pos_abs q hq0 hq1 10 (by decide)).ne'
    (pair5_mul_plus1_abs q hq0 hq1)
    (pair5_mul_plus2_abs q hq0 hq1)
  · linear_combination hminus
  · linear_combination hplus

/-- The degree-two relation for R(q^2) and S(q). -/
theorem signed_cross (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R (q^2)-(S q)^2 = -S q*R (q^2)^2*(R (q^2)+(S q)^2) := by
  let z := -q
  let r := -(q^((1:ℝ)/5))
  let A := pairR z 1 5 1
  let B := pairR z 1 5 2
  let C := pairR z 1 10 2
  let D := pairR z 1 10 4
  let E := pairR z 1 10 1
  let F := pairR z 1 10 3
  have hz0 : z ≠ 0 := neg_ne_zero.mpr hq0.ne'
  have hz1 : |z| < 1 := by dsimp [z]; simpa [abs_of_pos hq0] using hq1
  have hr : r^5=z := by
    dsimp [r,z]
    rw [show (-(q^((1:ℝ)/5)))^5=-(q^((1:ℝ)/5))^5 by ring,
      T1RRAnalytic.fifth_root q hq0]
  have hB := (pair_pos_abs z hz0 hz1 5 2 (by decide) (by decide)).ne'
  have hC := (pair_pos_abs z hz0 hz1 10 2 (by decide) (by decide)).ne'
  have hD := (pair_pos_abs z hz0 hz1 10 4 (by decide) (by decide)).ne'
  have hF := (pair_pos_abs z hz0 hz1 10 3 (by decide) (by decide)).ne'
  have h := degreeTwo_of_certificate z r A B C D E F hr hB hC hD hF
    (pair5_split1_abs z hz0 hz1) (pair5_split2_abs z hz0 hz1)
    (real_cleared_certificate_abs z hz0 hz1)
  have hu : r*A/B=-(S q) := by
    rw [RRThetaBridge.S_eq_rrUnit q hq0 hq1]
    simp only [r,A,B,z,RRThetaBridge.rrUnitR,pairR,one_mul,pow_one,
      show (5:ℕ)-1=4 by decide,show (5:ℕ)-2=3 by decide]
    ring
  have hv : r^2*C/D=R (q^2) := by
    rw [RRThetaBridge.R_eq_P5 (q^2) (pow_pos hq0 _)
      (pow_lt_one₀ hq0.le hq1 (by decide))]
    have hr2 : (q^2)^((1:ℝ)/5)=(q^((1:ℝ)/5))^2 := by
      rw [RRThetaBridge.fifth_root_sq q hq0,
        ← Real.rpow_natCast,← Real.rpow_mul hq0.le]
      norm_num
    rw [hr2]
    simp only [r,C,D,z,pairR,one_mul,
      show (10:ℕ)-2=8 by decide,show (10:ℕ)-4=6 by decide]
    rw [show (-q)^10=q^10 by ring,show (-q)^2=q^2 by ring,
      show (-q)^8=q^8 by ring,show (-q)^4=q^4 by ring,
      show (-q)^6=q^6 by ring,
      show (q^2)^5=q^10 by ring,
      show (q^2)^4=q^8 by ring,
      show (q^2)^2=q^4 by ring,
      show (q^2)^3=q^6 by ring]
    ring
  change (r^2*C/D)*(1-(r*A/B)*(r^2*C/D)^2)=
    (r*A/B)^2*(1+(r*A/B)*(r^2*C/D)^2) at h
  rw [hu,hv] at h
  linear_combination h

/-- Polynomial elimination for Entry 3.2.12. -/
theorem signed_elimination (x v y : ℝ)
    (hx : 0 < x) (hv : 0 < v) (hy : 0 < y)
    (hplus : y-x^2=x*y^2*(y+x^2))
    (hminus : y-v^2= -v*y^2*(y+v^2)) :
    x*v*(x-v)^4-x^2*v^2*(x-v)^2+2*x^3*v^3+
      (x-v)*(1+x^5*v^5)=0 := by
  let p := x*v
  let s := x-v
  let A := 1+p*s^3
  let B := p+p^3*s
  have hp : 0 < p := mul_pos hx hv
  have hxv : x+v ≠ 0 := (add_pos hx hv).ne'
  have F : x*y^3+x^3*y^2-y+x^2=0 := by
    linear_combination -hplus
  have G : -v*y^3-v^3*y^2-y+v^2=0 := by
    linear_combination -hminus
  have hf1 : (x+v)*(p+p*s*y^2-y)=0 := by
    dsimp [p,s]
    linear_combination v*F+x*G
  have h1 : p+p*s*y^2-y=0 :=
    (mul_eq_zero.mp hf1).resolve_left hxv
  have hf2 : (x+v)*((s^2+p+y)*y^2+s)=0 := by
    dsimp [p,s]
    linear_combination F-G
  have h2 : (s^2+p+y)*y^2+s=0 :=
    (mul_eq_zero.mp hf2).resolve_left hxv
  have hs : s ≠ 0 := by
    intro he
    have hzero : (p+y)*y^2=0 := by simpa [he] using h2
    exact (ne_of_gt (mul_pos (add_pos hp hy) (pow_pos hy 2))) hzero
  have h3 : y^2+s^2*y-p^2=0 := by
    linear_combination p*s*h2-(s^2+p+y)*h1
  have hBA : A*y=B := by
    dsimp [A,B]
    linear_combination -h1+p*s*h3
  have hfac : p*s*(p*s^4-p^2*s^2+2*p^3+s*(1+p^5))=0 := by
    calc
      _ = B^2+s^2*B*A-p^2*A^2 := by dsimp [A,B]; ring
      _ = A^2*(y^2+s^2*y-p^2) := by rw [← hBA]; ring
      _ = 0 := by rw [h3]; ring
  have he := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp.ne' hs)
  dsimp [p,s] at he
  convert he using 1 <;> (try rfl) <;> ring

end RNotes.PartI.Chapter03.RRSignedDegreeTwo

open RNotes.PartI.Chapter02 RNotes.PartI.Chapter03

/-- Entry 3.2.12. -/
theorem entry_3_2_12 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let u := R q
    let v := S q
    u*v*(u-v)^4-u^2*v^2*(u-v)^2+2*u^3*v^3+
      (u-v)*(1+u^5*v^5)=0 := by
  let x := R q
  let v := S q
  let y := R (q^2)
  change x*v*(x-v)^4-x^2*v^2*(x-v)^2+2*x^3*v^3+
    (x-v)*(1+x^5*v^5)=0
  have hx : 0 < x := T1RRAnalytic.R_pos q hq0 hq1
  have hy : 0 < y := T1RRAnalytic.R_pos (q^2) (pow_pos hq0 _)
    (pow_lt_one₀ hq0.le hq1 (by decide))
  have hv : 0 < v := by
    dsimp [v]
    rw [RRThetaBridge.S_eq_rrUnit q hq0 hq1]
    exact mul_pos (Real.rpow_pos_of_pos hq0 _)
      (RRThetaBridge.rrUnitR_pos (-q) (by simpa [abs_of_pos hq0] using hq1))
  have hden : y+x^2 ≠ 0 := (add_pos_of_pos_of_nonneg hy (sq_nonneg x)).ne'
  have hplus : y-x^2=x*y^2*(y+x^2) := by
    exact (div_eq_iff hden).mp (Entry_3_2_10.entry_3_2_10_a q hq0 hq1)
  have hminus : y-v^2= -v*y^2*(y+v^2) :=
    RRSignedDegreeTwo.signed_cross q hq0 hq1
  exact RRSignedDegreeTwo.signed_elimination x v y hx hv hy hplus hminus


