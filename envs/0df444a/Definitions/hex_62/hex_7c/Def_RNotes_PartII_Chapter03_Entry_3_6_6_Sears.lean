-- Prove2me | Definitions.hex_62.hex_7c.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Sears
-- name    : RNotes_PartII_Chapter03_Entry_3_6_6_Sears
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:27.525357+00:00
-- url     : https://prove2.me/theorems/627ce08f-2198-5084-906d-fe75e32e89a7
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_6_Sears
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_6_Sears` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_6_Sears of the rnote repository at ff7e780a.

import Definitions.hex_d1.hex_ea.Def_RNotes_PartII_Chapter02_LimitingSearsThomae
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The limiting Sears specialization used in Entry 3.6.6

The left series in Entry 3.6.6 is the limiting Sears--Thomae series with

```text
  (Q,A,B,D,E) = (q^2,-q,q^2,iq^2,-iq^2).
```

This file records the exact specialization.  It separates the hypergeometric
transformation already available in the repository from the additional
Appell--Lerch evaluation supplied by Part I, Entry 12.3.4.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_6_Sears

open RNotes
open RNotes.PartII.Chapter02.SearsThomae
open RNotes.PartII.Chapter02.LimitingSearsThomae

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n

noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

noncomputable def transformedTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n *
      Upstream.finiteQPoch Complex.I (q ^ 2) n /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (Complex.I * q ^ 2) (q ^ 2) n) *
    (Complex.I * q) ^ n

noncomputable def transformedSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, transformedTerm q n

theorem squaredBaseDomain (q : ℂ) (hq : chapterDomain q) :
    BaseDomain (q ^ 2) := by
  rw [BaseDomain, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem lowerAdmissible (u q : ℂ) (hu : ‖u‖ = 1)
    (hq : chapterDomain q) :
    DenominatorAdmissible (u * q ^ 2) (q ^ 2) := by
  have hq2 := squaredBaseDomain q hq
  have hparam : ‖u * q ^ 2‖ < 1 := by
    rw [norm_mul, hu, one_mul]
    exact hq2
  intro n
  exact PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (u * q ^ 2) (q ^ 2) hparam hq2 n

theorem finiteLowerPair (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (Complex.I * q ^ 2) (q ^ 2) n *
        Upstream.finiteQPoch (-Complex.I * q ^ 2) (q ^ 2) n =
      Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n := by
  have h := PartII.Chapter01.Entry_1_4_6.finitePoch_mul_neg
    (Complex.I * q ^ 2) (q ^ 2) n
  have hparameter : (Complex.I * q ^ 2) ^ 2 = -q ^ 4 := by
    rw [mul_pow, Complex.I_sq]
    ring
  have hbase : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [hparameter, hbase] at h
  simpa [neg_mul] using h

theorem limitingLeftTerm_eq_leftTerm
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (n : ℕ) :
    limitingLeftTerm (-q) (q ^ 2) (Complex.I * q ^ 2)
        (-Complex.I * q ^ 2) (q ^ 2) n =
      leftTerm q n := by
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2)
    (squaredBaseDomain q hq) n
  have hI := lowerAdmissible Complex.I q (by simp) hq n
  have hnegI := lowerAdmissible (-Complex.I) q (by simp) hq n
  have hratio :
      (Complex.I * q ^ 2) * (-Complex.I * q ^ 2) /
          ((-q) * q ^ 2) = -q := by
    field_simp [hq0]
    simp [Complex.I_sq]
  rw [limitingLeftTerm, leftTerm, hratio]
  rw [show (-Complex.I) * q ^ 2 = -(Complex.I * q ^ 2) by ring]
  field_simp [hEuler, hI, hnegI]
  have hpair :
      Upstream.finiteQPoch (q ^ 2 * Complex.I) (q ^ 2) n *
          Upstream.finiteQPoch (-(q ^ 2 * Complex.I)) (q ^ 2) n =
        Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n := by
    simpa [mul_comm] using finiteLowerPair q n
  rw [hpair]
  have hsign : (-1 : ℂ) ^ n * (-q) ^ n = q ^ n := by
    rw [← mul_pow]
    ring_nf
  rw [show (-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n *
      (-q) ^ n = Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ n by
    calc
      (-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n * (-q) ^ n =
          Upstream.finiteQPoch (-q) (q ^ 2) n *
            ((-1 : ℂ) ^ n * (-q) ^ n) := by ring
      _ = Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ n := by rw [hsign]]
  have hpower : q ^ n * (q ^ 2) ^ Nat.choose n 2 = q ^ (n ^ 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [Nat.add_comm]
    exact RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  rw [show Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ n *
      (q ^ 2) ^ Nat.choose n 2 =
        Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) by
    calc
      Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ n *
          (q ^ 2) ^ Nat.choose n 2 =
        Upstream.finiteQPoch (-q) (q ^ 2) n *
          (q ^ n * (q ^ 2) ^ Nat.choose n 2) := by ring
      _ = Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) := by
        rw [hpower]]

theorem limitingRightTerm_eq_transformedTerm
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    limitingRightTerm (-q) (q ^ 2) (Complex.I * q ^ 2)
        (-Complex.I * q ^ 2) (q ^ 2) n =
      transformedTerm q n := by
  have hDB : (Complex.I * q ^ 2) / (q ^ 2) = Complex.I := by
    field_simp [hq0]
  have hEA : (-Complex.I * q ^ 2) / (-q) = Complex.I * q := by
    field_simp [hq0]
  rw [limitingRightTerm, transformedTerm, hDB, hEA]

theorem limitingLeft_eq_leftSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    limitingLeft (-q) (q ^ 2) (Complex.I * q ^ 2)
        (-Complex.I * q ^ 2) (q ^ 2) =
      leftSeries q := by
  unfold limitingLeft leftSeries
  exact tsum_congr fun n => limitingLeftTerm_eq_leftTerm q hq hq0 n

theorem limitingRight_eq_transformedSeries (q : ℂ) (hq0 : q ≠ 0) :
    limitingRight (-q) (q ^ 2) (Complex.I * q ^ 2)
        (-Complex.I * q ^ 2) (q ^ 2) =
      transformedSeries q := by
  unfold limitingRight transformedSeries
  exact tsum_congr fun n => limitingRightTerm_eq_transformedTerm q hq0 n

/-- The exact limiting Sears--Thomae reduction of the left series. -/
theorem searsReduction
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-Complex.I * q ^ 2) (q ^ 2) * leftSeries q =
      qPochhammerInfinity (Complex.I * q) (q ^ 2) *
        transformedSeries q := by
  have hQ := squaredBaseDomain q hq
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hA0 : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hD0 : Complex.I * q ^ 2 ≠ 0 :=
    mul_ne_zero (by simp) hQ0
  have hE0 : -Complex.I * q ^ 2 ≠ 0 :=
    mul_ne_zero (by simp) hQ0
  have hEA : (-Complex.I * q ^ 2) / (-q) = Complex.I * q := by
    field_simp [hq0]
  have hEAnorm : ‖(-Complex.I * q ^ 2) / (-q)‖ < 1 := by
    rw [hEA, norm_mul, Complex.norm_I, one_mul]
    exact hq
  have hcross := limitingSearsThomae_crossMultiplied
    (-q) (q ^ 2) (Complex.I * q ^ 2) (-Complex.I * q ^ 2) (q ^ 2)
      hQ hQ0 hA0 hQ0 hD0 hE0 (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hEAnorm
      (lowerAdmissible Complex.I q (by simp) hq)
      (lowerAdmissible (-Complex.I) q (by simp) hq)
  rw [hEA, limitingLeft_eq_leftSeries q hq hq0,
    limitingRight_eq_transformedSeries q hq0] at hcross
  simpa only [neg_mul] using hcross

end RNotes.PartII.Chapter03.Entry_3_6_6_Sears


