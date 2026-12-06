-- Prove2me | Definitions.hex_56.hex_e3.Def_RNotes_PartII_Chapter03_Entry_3_4_4
-- name    : RNotes_PartII_Chapter03_Entry_3_4_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:41:42.320294+00:00
-- url     : https://prove2.me/theorems/56e37889-d277-585c-bb51-d0e0b687e1f5
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_4
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_4 of the rnote repository at 10f18208.

import Definitions.hex_4c.hex_3b.Def_RNotes_PartII_Chapter03_Entry_3_4_2_Capstone
import Definitions.hex_d2.hex_15.Def_RNotes_PartII_Chapter03_Entry_3_4_3
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.4.4

Entry 3.4.4 is equation (3.4.7):

```text
sum n >= 0, (-q;q^2)_n / (q;q)_(2n+1) q^((n+1)^2)
  = q psi(q^6) / psi(-q).
```

The source obtains this identity by setting `a=1` in Entry 3.4.2.  That
specialization is not available by direct application of the terminating
Watson proof: one of its centered backward products becomes `(1;q^2)_infinity`
and vanishes.  We therefore approach `a=1` through the same regular annulus
used for the removable value in Entry 3.4.1.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_4

open RNotes
open Filter
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide disk condition in force at Entry 3.4.4. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the left of (3.4.7). -/
noncomputable def term (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n /
      Upstream.finiteQPoch q q (2 * n + 1) *
    q ^ ((n + 1) ^ 2)

/-- The unilateral series on the left of (3.4.7). -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, term q n

/-- Entry 3.4.4 in the source's printed presentation. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    q * Chapter01.Entry_1_6_6.psi (q ^ 6) /
      Chapter01.Entry_1_6_6.psi (-q)

/-- Every denominator literally displayed in (3.4.7) is nonzero. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch q q (2 * n + 1) ≠ 0) ∧
    Chapter01.Entry_1_6_6.psi (-q) ≠ 0

/-- The chapter disk makes every finite denominator and the final `psi`
denominator nonzero. -/
theorem chapterDomain_denominatorAdmissible {q : ℂ}
    (hq : chapterDomain q) : DenominatorAdmissible q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnegq : ‖-q‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq
  constructor
  · exact fun n => finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n + 1)
  · rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q) (by
      first | exact hq
            | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta Chapter01.Entry_1_6_6.chapterDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] using hq)
            | (delta chapterDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] using hq)
            | simpa [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] using hq )]
    exact mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        ((-q) ^ 2) ((-q) ^ 2) (by simpa using hq2) (by simpa using hq2))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-(-q)) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hnegq)

/-! ## Product identities at the endpoint -/

/-- Gauss's product makes `psi` nonzero throughout the open unit disk. -/
theorem psi_ne_zero_of_norm_lt_one344 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Chapter01.Entry_1_6_6.psi Q ≠ 0 := by
  have hQ2 : ‖Q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct Q (by
    simpa [Chapter01.Entry_1_6_6.chapterDomain] using hQ)]
  exact mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_norm_lt_one
      (Q ^ 2) (Q ^ 2) hQ2 hQ2)
    (qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-Q) Q (by simpa using hQ) hQ)

/-- The Jacobi product at second parameter one is twice Gauss's triangular
number product. -/
theorem ramanujanTheta_base_one_eq_two_mul_psi344
    (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ramanujanTheta Q 1 = 2 * Chapter01.Entry_1_6_6.psi Q := by
  by_cases hQ0 : Q = 0
  · subst Q
    have hpsi0 : Chapter01.Entry_1_6_6.psi 0 = 1 := by
      have h := Chapter01.Entry_1_6_6.psi_eq_gaussProduct
        (0 : ℂ) (by norm_num [Chapter01.Entry_1_6_6.chapterDomain])
      simpa [qPochhammerInfinity, qPochhammerFactor] using h
    rw [Chapter02.Entry_2_3_4.ramanujanTheta_symm,
      ramanujanTheta_right_zero, hpsi0]
    norm_num
  · have htheta := ramanujanTheta_eq_thetaProduct
      Q 1 hQ0 (by norm_num) (by simpa using hQ)
    have hshift := qPochhammerInfinity_one_step (-1 : ℂ) Q hQ
    have hshift' : qPochhammerInfinity (-1 : ℂ) Q =
        2 * qPochhammerInfinity (-Q) Q := by
      convert hshift using 1 <;> (try rfl) <;> norm_num
    have hpair := qPochhammerInfinity_mul_neg Q Q hQ
    have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct Q (by
      simpa [Chapter01.Entry_1_6_6.chapterDomain] using hQ)
    rw [htheta]
    unfold ramanujanThetaProduct
    simp only [mul_one]
    rw [hshift', hpsi, ← hpair]
    ring

/-- The product identity which cancels all regular factors after the
`a=1` specialization. -/
theorem psi_mul_psi_neg_eq_product344 {q : ℂ} (hq : chapterDomain q) :
    Chapter01.Entry_1_6_6.psi q * Chapter01.Entry_1_6_6.psi (-q) =
      qPochhammerInfinity q q *
        qPochhammerInfinity (-q) (q ^ 2) *
          Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hneg : ‖-q‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct q (by
    first | exact hq
          | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Chapter01.Entry_1_6_6.chapterDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] using hq)
          | (delta chapterDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] using hq)
          | simpa [Chapter01.Entry_1_6_6.chapterDomain, chapterDomain] using hq )
  have hpsineg := Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q) (by
    simpa [Chapter01.Entry_1_6_6.chapterDomain] using hneg)
  have hpsi2 := Chapter01.Entry_1_6_6.psi_eq_gaussProduct (q ^ 2) (by
    simpa [Chapter01.Entry_1_6_6.chapterDomain] using hq2)
  have hsplitq := qPochhammerInfinity_even_odd q q hq
  have hsplitneg := qPochhammerInfinity_even_odd (-q) q hq
  have hsplitalt := qPochhammerInfinity_even_odd q (-q) hneg
  have hpair := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  have hpsineg' : Chapter01.Entry_1_6_6.psi (-q) =
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
        qPochhammerInfinity q (-q) := by
    convert hpsineg using 1 <;> (try rfl) <;> ring
  have hpsi2' : Chapter01.Entry_1_6_6.psi (q ^ 2) =
      qPochhammerInfinity (q ^ 4) (q ^ 4) *
        qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert hpsi2 using 1 <;> (try rfl) <;> ring
  have hsplitq' : qPochhammerInfinity q q =
      qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    convert hsplitq using 1 <;> (try rfl) <;> ring
  have hsplitneg' : qPochhammerInfinity (-q) q =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert hsplitneg using 1 <;> (try rfl) <;> ring
  have hsplitalt' : qPochhammerInfinity q (-q) =
      qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert hsplitalt using 1 <;> (try rfl) <;> ring
  have hpair' : qPochhammerInfinity (q ^ 2) (q ^ 2) *
      qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    convert hpair using 1 <;> (try rfl) <;> ring
  rw [hpsi, hpsineg', hpsi2', hsplitq', hsplitneg', hsplitalt',
    ← hpair']
  ring

/-- The complete product quotient in Entry 3.4.2 has the right side printed
in Entry 3.4.4 when `a=1`. -/
theorem sourceQuotient_one344 {q : ℂ} (hq : chapterDomain q) :
    Entry_3_4_2.sourceNumerator 1 q /
        Entry_3_4_2.sourceProductDenominator 1 q =
      q * Chapter01.Entry_1_6_6.psi (q ^ 6) /
        Chapter01.Entry_1_6_6.psi (-q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hneg : ‖-q‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq
  have htheta2 := ramanujanTheta_base_one_eq_two_mul_psi344 (q ^ 2) hq2
  have htheta6 := ramanujanTheta_base_one_eq_two_mul_psi344 (q ^ 6) hq6
  have hbridge := psi_mul_psi_neg_eq_product344 hq
  have hPq : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hPneg : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2) hneg hq2
  have hpsi2 : Chapter01.Entry_1_6_6.psi (q ^ 2) ≠ 0 :=
    psi_ne_zero_of_norm_lt_one344 (q ^ 2) hq2
  have hpsineg : Chapter01.Entry_1_6_6.psi (-q) ≠ 0 :=
    psi_ne_zero_of_norm_lt_one344 (-q) hneg
  have hden : qPochhammerInfinity q q *
      qPochhammerInfinity (-q) (q ^ 2) *
        (2 * Chapter01.Entry_1_6_6.psi (q ^ 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPq hPneg) (mul_ne_zero (by norm_num) hpsi2)
  unfold Entry_3_4_2.sourceNumerator
    Entry_3_4_2.sourceProductDenominator
  norm_num only [one_pow, div_one, one_mul]
  rw [htheta6, htheta2]
  apply (div_eq_div_iff hden hpsineg).2
  calc
    (q * Chapter01.Entry_1_6_6.psi q *
          (2 * Chapter01.Entry_1_6_6.psi (q ^ 6))) *
          Chapter01.Entry_1_6_6.psi (-q) =
        2 * q * Chapter01.Entry_1_6_6.psi (q ^ 6) *
          (Chapter01.Entry_1_6_6.psi q *
            Chapter01.Entry_1_6_6.psi (-q)) := by ring
    _ = 2 * q * Chapter01.Entry_1_6_6.psi (q ^ 6) *
          (qPochhammerInfinity q q *
            qPochhammerInfinity (-q) (q ^ 2) *
              Chapter01.Entry_1_6_6.psi (q ^ 2)) := by rw [hbridge]
    _ = (q * Chapter01.Entry_1_6_6.psi (q ^ 6)) *
          (qPochhammerInfinity q q *
            qPochhammerInfinity (-q) (q ^ 2) *
              (2 * Chapter01.Entry_1_6_6.psi (q ^ 2))) := by ring

/-! ## Exact specialization of the left side of Entry 3.4.2 -/

/-- The source summand is literally the first Entry 3.4.2 summand at `a=1`. -/
theorem term_eq_entry342_firstTerm (q : ℂ) (n : ℕ) :
    term q n = Entry_3_4_2.firstTerm 1 q n := by
  norm_num [term, Entry_3_4_2.firstTerm]

/-- The first source series is Entry 3.4.2's first series at `a=1`. -/
theorem leftSeries_eq_entry342_firstSeries (q : ℂ) :
    leftSeries q = Entry_3_4_2.firstSeries 1 q := by
  exact tsum_congr (term_eq_entry342_firstTerm q)

/-- Every summand in Entry 3.4.2's second series vanishes at `a=1`. -/
@[simp] theorem entry342_secondTerm_one (q : ℂ) (m : ℕ) :
    Entry_3_4_2.secondTerm 1 q m = 0 := by
  have hzero : Upstream.finiteQPoch (1 : ℂ) q (2 * m + 1) = 0 := by
    rw [show 2 * m + 1 = 1 + 2 * m by omega, finiteQPoch_add]
    simp [Upstream.finiteQPoch]
  unfold Entry_3_4_2.secondTerm
  norm_num only [one_div, inv_one]
  rw [hzero]
  simp

/-- Hence the complete second series disappears at the specialization. -/
@[simp] theorem entry342_secondSeries_one (q : ℂ) :
    Entry_3_4_2.secondSeries 1 q = 0 := by
  simp [Entry_3_4_2.secondSeries]

/-! ## Regular annulus for the Entry 3.4.2 proof route -/

/-- Moving one factor backward in an infinite q-Pochhammer product preserves
nonvanishing when both the initial factor and shifted tail are nonzero. -/
theorem qPochhammerInfinity_predecessor_ne_zero344
    (x Q : ℂ) (hQ : ‖Q‖ < 1) (hfactor : 1 - x ≠ 0)
    (hshift : qPochhammerInfinity (x * Q) Q ≠ 0) :
    qPochhammerInfinity x Q ≠ 0 := by
  rw [qPochhammerInfinity_eq_finite_mul_shift x Q hQ 1]
  simpa [Upstream.finiteQPoch] using mul_ne_zero hfactor hshift

/-- Entry 3.4.2's displayed denominators are regular throughout the annulus
`|q| < |a| < 1`. -/
theorem entry342_denominatorAdmissible_of_norm_between
    {a q : ℂ} (hq0 : q ≠ 0) (hqa : ‖q‖ < ‖a‖) (ha : ‖a‖ < 1) :
    Entry_3_4_2.DenominatorAdmissible a q := by
  have h341 := Entry_3_4_1.denominatorAdmissible_of_norm_between hq0 hqa ha
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_lt_mul ha (hqa.trans ha).le (norm_pos_iff.mpr hq0)
      (by norm_num)).trans_eq (mul_one 1)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) (hqa.trans ha) (by norm_num)
  have ha0 : a ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))
  have hqaDiv : ‖q / a‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ha0)).2 hqa
  exact ⟨
    fun n => finiteQPoch_ne_zero_of_norm_lt_one
      (a * q) q haq (hqa.trans ha) (2 * n + 1),
    fun n => finiteQPoch_ne_zero_of_norm_lt_one
      (-q / a) (q ^ 2) (by simpa using hqaDiv) hq2 (n + 1),
    ha0,
    h341.2.2.1,
    h341.2.2.2.1,
    by rw [Chapter02.Entry_2_3_4.ramanujanTheta_symm]
       exact h341.2.2.2.2⟩

/-- The two-sided product package required by Entry 3.4.2 follows from the
same annulus.  The six fields absent from Entry 3.4.1 are either smaller
forward parameters or one-step predecessors of its backward products. -/
theorem entry342_watsonCauchyProductRegular_of_norm_between
    {a q : ℂ} (hq0 : q ≠ 0) (hqa : ‖q‖ < ‖a‖) (ha : ‖a‖ < 1)
    (ha1 : a ≠ 1) : Entry_3_4_2.WatsonCauchyProductRegular a q := by
  have hq : ‖q‖ < 1 := hqa.trans ha
  have ha0 : a ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))
  have hsource341 : Entry_3_4_1.sourceDomain a q := ⟨hq, ha0⟩
  have hden341 := Entry_3_4_1.denominatorAdmissible_of_norm_between hq0 hqa ha
  have hbailey := Entry_3_4_1.baileyProductAdmissible_of_norm_between hqa ha
  have h341 := Entry_3_4_1.watsonCauchyProductRegular_of_admissible
    hsource341 ha1 hden341 hbailey
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_lt_mul ha hq.le (norm_pos_iff.mpr hq0)
      (by norm_num)).trans_eq (mul_one 1)
  have haq0 : a * q ≠ 0 := mul_ne_zero ha0 hq0
  have ha2q2 : ‖a ^ 2 * q ^ 2‖ < 1 := by
    rw [← mul_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (a * q)) haq (by norm_num)
  have hSQforward :
      qPochhammerInfinity (a ^ 2 * (q ^ 2) ^ 2) (q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ ?_ hQ
    simp only [norm_mul, norm_pow]
    have hq4 : (‖q‖ ^ 2) ^ 2 < 1 := by
      simpa only [norm_pow] using
        (pow_lt_one₀ (norm_nonneg (q ^ 2)) hQ (by norm_num))
    have ha2 : ‖a‖ ^ 2 < 1 :=
      pow_lt_one₀ (norm_nonneg a) ha (by norm_num)
    calc
      ‖a‖ ^ 2 * (‖q‖ ^ 2) ^ 2 < 1 * (‖q‖ ^ 2) ^ 2 :=
        mul_lt_mul_of_pos_right ha2
          (pow_pos (pow_pos (norm_pos_iff.mpr hq0) 2) 2)
      _ < 1 * 1 := mul_lt_mul_of_pos_left hq4 (by norm_num)
      _ = 1 := by ring
  have haqQnorm : ‖a * q * (q ^ 2)‖ < 1 := by
    rw [norm_mul]
    calc
      ‖a * q‖ * ‖q ^ 2‖ < 1 * ‖q ^ 2‖ :=
        mul_lt_mul_of_pos_right haq
          (norm_pos_iff.mpr (pow_ne_zero 2 hq0))
      _ < 1 * 1 := mul_lt_mul_of_pos_left hQ (by norm_num)
      _ = 1 := by ring
  have haqQforward :
      qPochhammerInfinity (a * q * (q ^ 2)) (q ^ 2) ≠ 0 := by
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ haqQnorm hQ
  have hnegAqQforward :
      qPochhammerInfinity (-a * q * (q ^ 2)) (q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ ?_ hQ
    simpa only [norm_mul, norm_neg] using haqQnorm
  have hinvAqNorm : 1 < ‖1 / (a * q)‖ := by
    rw [norm_div, norm_one]
    exact one_lt_one_div (norm_pos_iff.mpr haq0) haq
  have hfactorAq : 1 - 1 / (a * q) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hnorm : ‖1 / (a * q)‖ = 1 := by
      simpa using congrArg norm heq.symm
    exact (ne_of_gt hinvAqNorm) hnorm
  have hfactorNegAq : 1 - (-1 / (a * q)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hnorm : ‖1 / (a * q)‖ = 1 := by
      simpa only [norm_div, norm_neg, norm_one] using congrArg norm heq.symm
    exact (ne_of_gt hinvAqNorm) hnorm
  have hfactorSQ : 1 - 1 / (a ^ 2 * q ^ 2) ≠ 0 := by
    have hbase0 : a ^ 2 * q ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha0)
      (pow_ne_zero 2 hq0)
    have hinvNorm : 1 < ‖1 / (a ^ 2 * q ^ 2)‖ := by
      rw [norm_div, norm_one]
      exact one_lt_one_div (norm_pos_iff.mpr hbase0) ha2q2
    apply sub_ne_zero.mpr
    intro heq
    have hnorm : ‖1 / (a ^ 2 * q ^ 2)‖ = 1 := by
      simpa using congrArg norm heq.symm
    exact (ne_of_gt hinvNorm) hnorm
  have hSQbackward :
      qPochhammerInfinity (1 / (a ^ 2 * q ^ 2)) (q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_predecessor_ne_zero344 _ _ hQ hfactorSQ
    convert h341.AQ_backward using 2 <;> (try rfl) <;> field_simp [ha0, hq0] <;> ring
  have haqQbackward :
      qPochhammerInfinity (1 / (a * q)) (q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_predecessor_ne_zero344 _ _ hQ hfactorAq
    convert h341.aq_backward using 2 <;> (try rfl) <;> field_simp [ha0, hq0] <;> ring
  have hnegAqQbackward :
      qPochhammerInfinity (-1 / (a * q)) (q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_predecessor_ne_zero344 _ _ hQ hfactorNegAq
    convert h341.negAq_backward using 2 <;> (try rfl) <;> field_simp [ha0, hq0] <;> ring
  exact
    { S_forward := h341.AQ_forward
      S_backward := h341.AQ_backward
      SQ_forward := hSQforward
      SQ_backward := hSQbackward
      aQ_forward := h341.aQ_forward
      aQ_backward := h341.aQ_backward
      aq_forward := h341.aq_forward
      aq_backward := h341.aq_backward
      aqQ_forward := haqQforward
      aqQ_backward := haqQbackward
      negAq_forward := h341.negAq_forward
      negAq_backward := h341.negAq_backward
      negAqQ_forward := hnegAqQforward
      negAqQ_backward := hnegAqQbackward
      q_forward := h341.q_forward }

/-! ## Dominated convergence of the two Entry 3.4.2 series -/

/-- Each first-series summand converges under the radial specialization
`a_N -> 1`. -/
theorem tendsto_entry342_firstTerm_specialParameter
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ => Entry_3_4_2.firstTerm
        (Entry_3_4_1.specialParameter q N) q n)
      atTop (nhds (Entry_3_4_2.firstTerm 1 q n)) := by
  have ha := Entry_3_4_1.tendsto_specialParameter q
  have hnumParameter : Tendsto
      (fun N : ℕ => -Entry_3_4_1.specialParameter q N * q)
      atTop (nhds (-q)) := by
    convert ha.neg.mul_const q using 1 <;> (try rfl) <;> ring
  have hdenParameter : Tendsto
      (fun N : ℕ => Entry_3_4_1.specialParameter q N * q)
      atTop (nhds q) := by
    convert ha.mul_const q using 1 <;> (try rfl) <;> ring
  have hnum := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q ^ 2) hnumParameter n
  have hden := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q) hdenParameter (2 * n + 1)
  have hden0 : Upstream.finiteQPoch q q (2 * n + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n + 1)
  have hpow := ha.pow (n + 1)
  simpa [Entry_3_4_2.firstTerm] using
    (((hnum.div hden hden0).mul hpow).mul_const (q ^ ((n + 1) ^ 2)))

/-- Tannery's theorem passes `a_N -> 1` through Entry 3.4.2's first
unilateral series. -/
theorem tendsto_entry342_firstSeries_specialParameter
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => Entry_3_4_2.firstSeries
        (Entry_3_4_1.specialParameter q N) q)
      atTop (nhds (Entry_3_4_2.firstSeries 1 q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound
      (-q) (q ^ 2) 1 hq2
  have hC₁0 : 0 ≤ C₁ :=
    (Chapter01.Entry_1_7_1.pochDiskMajorant_nonneg
      (-q) (q ^ 2) 1 0).trans (hC₁ 0)
  have hrealBase : ‖(((‖q‖ : ℝ) : ℂ))‖ < 1 := by
    first | exact hq | (have hsimpa_aux := hq; simp [Complex.norm_real, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [Complex.norm_real, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Complex.norm_real; simpa [Complex.norm_real, chapterDomain] using hq) | (delta chapterDomain; simpa [Complex.norm_real, chapterDomain] using hq) | simpa [Complex.norm_real, chapterDomain] using hq
  have hrealParam : ‖(((‖q‖ : ℝ) : ℂ))‖ < 1 := hrealBase
  have hrealInf : qPochhammerInfinity
      (((‖q‖ : ℝ) : ℂ)) (((‖q‖ : ℝ) : ℂ)) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hrealParam hrealBase
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (((‖q‖ : ℝ) : ℂ)) (((‖q‖ : ℝ) : ℂ)) hrealBase hrealInf
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (Upstream.finiteQPoch (((‖q‖ : ℝ) : ℂ))
        (((‖q‖ : ℝ) : ℂ)) 0)⁻¹).trans (hC₂ 0)
  have hbound : Summable
      (fun n : ℕ => (C₁ * C₂) *
        ‖thetaNatTerm q (q ^ 2) (n + 1)‖) :=
    ((summable_thetaNatTerm q (q ^ 2) hq2).norm.comp_injective
      Nat.succ_injective).mul_left (C₁ * C₂)
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖Entry_3_4_2.firstTerm
        (Entry_3_4_1.specialParameter q N) q n‖ ≤
        (C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) (n + 1)‖ := by
    apply Eventually.of_forall
    intro N n
    have ha := Entry_3_4_1.specialParameter_norm_lt_one hq N
    have hnum :
        ‖Upstream.finiteQPoch
          (-Entry_3_4_1.specialParameter q N * q) (q ^ 2) n‖ ≤ C₁ := by
      calc
        ‖Upstream.finiteQPoch
            (-Entry_3_4_1.specialParameter q N * q) (q ^ 2) n‖ =
            ‖Upstream.finiteQPoch
              (Entry_3_4_1.specialParameter q N * (-q)) (q ^ 2) n‖ := by
              ring
        _ ≤ Chapter01.Entry_1_7_1.pochDiskMajorant
              (-q) (q ^ 2) 1 n :=
          Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
            (-q) (q ^ 2) (Entry_3_4_1.specialParameter q N) 1
              (by norm_num) ha.le n
        _ ≤ C₁ := hC₁ n
    have hdenParameter :
        ‖Entry_3_4_1.specialParameter q N * q‖ ≤ ‖q‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right ha.le (norm_nonneg q)
    have hden :
        ‖(Upstream.finiteQPoch
          (Entry_3_4_1.specialParameter q N * q) q (2 * n + 1))⁻¹‖ ≤ C₂ :=
      (Entry_3_4_3.norm_inv_finiteQPoch_le_real_minorant
        (Entry_3_4_1.specialParameter q N * q) q ‖q‖
        (norm_nonneg q) hq hq hdenParameter (2 * n + 1)).trans
          (hC₂ (2 * n + 1))
    have hapow : ‖Entry_3_4_1.specialParameter q N‖ ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ha.le
    have hweight : ‖q‖ ^ ((n + 1) ^ 2) =
        ‖thetaNatTerm q (q ^ 2) (n + 1)‖ := by
      simpa only [norm_mul, norm_pow, norm_one, one_pow, one_mul] using
        congrArg norm
          (Entry_3_4_2.shiftedQuadraticWeight_eq_thetaNatTerm 1 q n)
    rw [Entry_3_4_2.firstTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow]
    calc
      ‖Upstream.finiteQPoch
            (-Entry_3_4_1.specialParameter q N * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch
            (Entry_3_4_1.specialParameter q N * q) q (2 * n + 1))⁻¹‖ *
          ‖Entry_3_4_1.specialParameter q N‖ ^ (n + 1) *
            ‖q‖ ^ ((n + 1) ^ 2) ≤
        C₁ * C₂ * 1 * ‖q‖ ^ ((n + 1) ^ 2) := by gcongr
      _ = (C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) (n + 1)‖ := by
        rw [← hweight]
        ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_entry342_firstTerm_specialParameter hq) hdominated
  simpa [Entry_3_4_2.firstSeries] using ht

/-- Each second-series summand converges under the radial specialization. -/
theorem tendsto_entry342_secondTerm_specialParameter
    {q : ℂ} (hq : chapterDomain q) (m : ℕ) :
    Tendsto
      (fun N : ℕ => Entry_3_4_2.secondTerm
        (Entry_3_4_1.specialParameter q N) q m)
      atTop (nhds (Entry_3_4_2.secondTerm 1 q m)) := by
  have ha := Entry_3_4_1.tendsto_specialParameter q
  have hinv := ha.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  have hnumParameter : Tendsto
      (fun N : ℕ => 1 / Entry_3_4_1.specialParameter q N)
      atTop (nhds 1) := by
    simpa [div_eq_mul_inv] using hinv
  have hdenParameter : Tendsto
      (fun N : ℕ => -q / Entry_3_4_1.specialParameter q N)
      atTop (nhds (-q)) := by
    convert hinv.const_mul (-q) using 1 <;> (try rfl) <;> ring
  have hnum := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q) hnumParameter (2 * m + 1)
  have hden := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q ^ 2) hdenParameter (m + 1)
  have hden0 : Upstream.finiteQPoch (-q) (q ^ 2) (m + 1) ≠ 0 := by
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    exact finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2)
      (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2 (m + 1)
  simpa [Entry_3_4_2.secondTerm] using
    (hnum.div hden hden0).mul_const (q ^ (m + 1))

/-- Tannery's theorem also passes the radial limit through the second
unilateral series.  A fixed intermediate radius controls both reciprocal
parameter families uniformly. -/
theorem tendsto_entry342_secondSeries_specialParameter
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => Entry_3_4_2.secondSeries
        (Entry_3_4_1.specialParameter q N) q)
      atTop (nhds (Entry_3_4_2.secondSeries 1 q)) := by
  let r₀ : ℝ := Entry_3_4_3.negativeSpecialParameterLowerRadius q
  let R : ℝ := 1 / r₀
  let ρ : ℝ := ‖q‖ / r₀
  have hr₀pos : 0 < r₀ :=
    Entry_3_4_3.negativeSpecialParameterLowerRadius_pos q
  have hqr₀ : ‖q‖ < r₀ :=
    Entry_3_4_3.norm_lt_negativeSpecialParameterLowerRadius hq
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    rw [div_lt_one hr₀pos]
    exact hqr₀
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound 1 q R hq
  have hC₁0 : 0 ≤ C₁ :=
    (Chapter01.Entry_1_7_1.pochDiskMajorant_nonneg 1 q R 0).trans (hC₁ 0)
  have hrealBase : ‖(((‖q ^ 2‖ : ℝ) : ℂ))‖ < 1 := by
    simpa [Complex.norm_real] using hq2
  have hrealParam : ‖(((ρ : ℝ) : ℂ))‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hρ0] using hρ1
  have hrealInf : qPochhammerInfinity
      (((ρ : ℝ) : ℂ)) (((‖q ^ 2‖ : ℝ) : ℂ)) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hrealParam hrealBase
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (((ρ : ℝ) : ℂ)) (((‖q ^ 2‖ : ℝ) : ℂ)) hrealBase hrealInf
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (Upstream.finiteQPoch (((ρ : ℝ) : ℂ))
        (((‖q ^ 2‖ : ℝ) : ℂ)) 0)⁻¹).trans (hC₂ 0)
  have hbound : Summable
      (fun m : ℕ => (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (C₁ * C₂ * ‖q‖)
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      ‖Entry_3_4_2.secondTerm
        (Entry_3_4_1.specialParameter q N) q m‖ ≤
        (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m := by
    apply Eventually.of_forall
    intro N m
    have haLower : r₀ ≤ ‖Entry_3_4_1.specialParameter q N‖ := by
      have hneg := Entry_3_4_3.negativeSpecialParameterLowerRadius_le_norm hq N
      simpa [Entry_3_4_3.negativeSpecialParameter] using hneg
    have ha0 : 0 < ‖Entry_3_4_1.specialParameter q N‖ :=
      hr₀pos.trans_le haLower
    have hinvNorm : ‖1 / Entry_3_4_1.specialParameter q N‖ ≤ R := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hr₀pos haLower
    have hnum :
        ‖Upstream.finiteQPoch
          (1 / Entry_3_4_1.specialParameter q N) q (2 * m + 1)‖ ≤ C₁ := by
      calc
        ‖Upstream.finiteQPoch
            (1 / Entry_3_4_1.specialParameter q N) q (2 * m + 1)‖ =
            ‖Upstream.finiteQPoch
              ((1 / Entry_3_4_1.specialParameter q N) * 1) q
                (2 * m + 1)‖ := by simp
        _ ≤ Chapter01.Entry_1_7_1.pochDiskMajorant
              1 q R (2 * m + 1) :=
          Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
            1 q (1 / Entry_3_4_1.specialParameter q N) R hR0 hinvNorm
              (2 * m + 1)
        _ ≤ C₁ := hC₁ (2 * m + 1)
    have hdenParameter :
        ‖-q / Entry_3_4_1.specialParameter q N‖ ≤ ρ := by
      rw [norm_div, norm_neg]
      exact div_le_div_of_nonneg_left (norm_nonneg q) hr₀pos haLower
    have hden :
        ‖(Upstream.finiteQPoch
          (-q / Entry_3_4_1.specialParameter q N) (q ^ 2) (m + 1))⁻¹‖ ≤
            C₂ :=
      (Entry_3_4_3.norm_inv_finiteQPoch_le_real_minorant
        (-q / Entry_3_4_1.specialParameter q N) (q ^ 2) ρ
        hρ0 hρ1 hq2 hdenParameter (m + 1)).trans (hC₂ (m + 1))
    rw [Entry_3_4_2.secondTerm, div_eq_mul_inv, norm_mul, norm_mul,
      norm_pow, pow_succ]
    calc
      ‖Upstream.finiteQPoch
            (1 / Entry_3_4_1.specialParameter q N) q (2 * m + 1)‖ *
          ‖(Upstream.finiteQPoch
            (-q / Entry_3_4_1.specialParameter q N) (q ^ 2) (m + 1))⁻¹‖ *
          (‖q‖ ^ m * ‖q‖) ≤ C₁ * C₂ * (‖q‖ ^ m * ‖q‖) := by
        gcongr
      _ = (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m := by ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_entry342_secondTerm_specialParameter hq) hdominated
  simpa [Entry_3_4_2.secondSeries] using ht

/-! ## Continuity of the complete right side -/

/-- Jacobi's numerator theta product with the factor at parameter `-a^3`
shifted once.  At `a=1` every remaining variable q-Pochhammer parameter is
strictly inside its base disk. -/
noncomputable def regularNumeratorTheta344 (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-(q ^ 6 / a ^ 3)) (q ^ 6) *
    ((1 + a ^ 3) *
      qPochhammerInfinity (-(a ^ 3) * q ^ 6) (q ^ 6)) *
        qPochhammerInfinity (q ^ 6) (q ^ 6)

/-- Jacobi's denominator theta product with the factor at parameter `-a`
shifted once. -/
noncomputable def regularDenominatorTheta344 (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2) *
    ((1 + a) * qPochhammerInfinity (-a * q ^ 2) (q ^ 2)) *
      qPochhammerInfinity (q ^ 2) (q ^ 2)

/-- The Entry 3.4.2 quotient after both theta functions have been replaced
by their regularized Jacobi products. -/
noncomputable def regularSourceQuotient344 (a q : ℂ) : ℂ :=
  q * Chapter01.Entry_1_6_6.psi q * regularNumeratorTheta344 a q /
    (a * qPochhammerInfinity (a * q) q *
      qPochhammerInfinity (-q / a) (q ^ 2) *
        regularDenominatorTheta344 a q)

/-- The numerator theta is exactly its regularized Jacobi product away from
the reciprocal-coordinate singularity `a=0`. -/
theorem numeratorTheta_eq_regular344 {a q : ℂ}
    (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : chapterDomain q) :
    ramanujanTheta (q ^ 6 / a ^ 3) (a ^ 3) =
      regularNumeratorTheta344 a q := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hx : q ^ 6 / a ^ 3 ≠ 0 :=
    div_ne_zero (pow_ne_zero 6 hq0) (pow_ne_zero 3 ha)
  have hy : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
  have hbase : q ^ 6 / a ^ 3 * a ^ 3 = q ^ 6 := by
    field_simp [ha]
  have htheta := ramanujanTheta_eq_thetaProduct
    (q ^ 6 / a ^ 3) (a ^ 3) hx hy (by simpa [hbase] using hq6)
  have hstep := qPochhammerInfinity_one_step (-(a ^ 3)) (q ^ 6) hq6
  rw [htheta]
  unfold ramanujanThetaProduct regularNumeratorTheta344
  rw [hbase, hstep]
  ring

/-- The denominator theta is exactly its regularized Jacobi product. -/
theorem denominatorTheta_eq_regular344 {a q : ℂ}
    (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : chapterDomain q) :
    ramanujanTheta (q ^ 2 / a) a = regularDenominatorTheta344 a q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hx : q ^ 2 / a ≠ 0 := div_ne_zero (pow_ne_zero 2 hq0) ha
  have hbase : q ^ 2 / a * a = q ^ 2 := by field_simp [ha]
  have htheta := ramanujanTheta_eq_thetaProduct
    (q ^ 2 / a) a hx ha (by simpa [hbase] using hq2)
  have hstep := qPochhammerInfinity_one_step (-a) (q ^ 2) hq2
  rw [htheta]
  unfold ramanujanThetaProduct regularDenominatorTheta344
  rw [hbase, hstep]
  ring

/-- The literal Entry 3.4.2 right side agrees with the regularized product
quotient wherever the theta product formula applies. -/
theorem sourceQuotient_eq_regular344 {a q : ℂ}
    (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : chapterDomain q) :
    Entry_3_4_2.sourceNumerator a q /
        Entry_3_4_2.sourceProductDenominator a q =
      regularSourceQuotient344 a q := by
  rw [Entry_3_4_2.sourceNumerator,
    Entry_3_4_2.sourceProductDenominator,
    numeratorTheta_eq_regular344 ha hq0 hq,
    denominatorTheta_eq_regular344 ha hq0 hq]
  rfl

/-- The regularized product quotient is continuous at `a=1`. -/
theorem continuousAt_regularSourceQuotient344_one
    {q : ℂ} (hq : chapterDomain q) :
    ContinuousAt (fun a : ℂ => regularSourceQuotient344 a q) 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hn₁ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => -(q ^ 6 / a ^ 3)) (Q := q ^ 6) (x := 1)
      (by fun_prop (disch := norm_num)) (by simpa using hq6) hq6
  have hn₂ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => -(a ^ 3) * q ^ 6) (Q := q ^ 6) (x := 1)
      (by fun_prop) (by simpa using hq6) hq6
  have hnumTheta : ContinuousAt
      (fun a : ℂ => regularNumeratorTheta344 a q) 1 := by
    unfold regularNumeratorTheta344
    exact (hn₁.mul
      ((continuousAt_const.add (continuousAt_id.pow 3)).mul hn₂)).mul
        continuousAt_const
  have hd₁ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => -(q ^ 2 / a)) (Q := q ^ 2) (x := 1)
      (by fun_prop (disch := norm_num)) (by simpa using hq2) hq2
  have hd₂ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => -a * q ^ 2) (Q := q ^ 2) (x := 1)
      (by fun_prop) (by simpa using hq2) hq2
  have hdenTheta : ContinuousAt
      (fun a : ℂ => regularDenominatorTheta344 a q) 1 := by
    unfold regularDenominatorTheta344
    exact (hd₁.mul ((continuousAt_const.add continuousAt_id).mul hd₂)).mul
      continuousAt_const
  have haq :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => a * q) (Q := q) (x := 1)
      (by fun_prop) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
  have hnegqa :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => -q / a) (Q := q ^ 2) (x := 1)
      (by fun_prop (disch := norm_num)) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2
  have hnum : ContinuousAt
      (fun a : ℂ => q * Chapter01.Entry_1_6_6.psi q *
        regularNumeratorTheta344 a q) 1 :=
    continuousAt_const.mul hnumTheta
  have hdenCont : ContinuousAt
      (fun a : ℂ => a * qPochhammerInfinity (a * q) q *
        qPochhammerInfinity (-q / a) (q ^ 2) *
          regularDenominatorTheta344 a q) 1 :=
    ((continuousAt_id.mul haq).mul hnegqa).mul hdenTheta
  have hnegq : ‖-q‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq
  have hPq : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hPneg : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2) hnegq hq2
  have hPnegq2 : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
  have hPq2 : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  have hdenThetaOne : regularDenominatorTheta344 1 q ≠ 0 := by
    norm_num [regularDenominatorTheta344]
    exact ⟨hPnegq2, hPq2⟩
  have hden0 :
      (1 : ℂ) * qPochhammerInfinity ((1 : ℂ) * q) q *
          qPochhammerInfinity (-q / (1 : ℂ)) (q ^ 2) *
            regularDenominatorTheta344 1 q ≠ 0 := by
    norm_num
    exact ⟨⟨hPq, hPneg⟩, hdenThetaOne⟩
  unfold regularSourceQuotient344
  exact hnum.div hdenCont hden0

/-- The literal Entry 3.4.2 quotient converges to its regular `a=1` value
along the canonical annular sequence. -/
theorem tendsto_sourceQuotient_specialParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        Entry_3_4_2.sourceNumerator (Entry_3_4_1.specialParameter q N) q /
          Entry_3_4_2.sourceProductDenominator
            (Entry_3_4_1.specialParameter q N) q)
      atTop
      (nhds (Entry_3_4_2.sourceNumerator 1 q /
        Entry_3_4_2.sourceProductDenominator 1 q)) := by
  have hregular := (continuousAt_regularSourceQuotient344_one hq).tendsto.comp
    (Entry_3_4_1.tendsto_specialParameter q)
  have hsource : Tendsto
      (fun N : ℕ =>
        Entry_3_4_2.sourceNumerator (Entry_3_4_1.specialParameter q N) q /
          Entry_3_4_2.sourceProductDenominator
            (Entry_3_4_1.specialParameter q N) q)
      atTop (nhds (regularSourceQuotient344 1 q)) := by
    apply hregular.congr'
    apply Eventually.of_forall
    intro N
    have hqa := Entry_3_4_1.norm_lt_specialParameter hq N
    have ha0 : Entry_3_4_1.specialParameter q N ≠ 0 :=
      norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))
    exact (sourceQuotient_eq_regular344 ha0 hq0 hq).symm
  simpa only [sourceQuotient_eq_regular344 (a := (1 : ℂ))
    (q := q) (by norm_num) hq0 hq] using hsource

/-! ## Entry 3.4.4 -/

/-- Entry 3.4.2 holds at every regular member of the radial sequence. -/
theorem entry342_statement_specialParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    Entry_3_4_2.statement (Entry_3_4_1.specialParameter q N) q := by
  have hqa := Entry_3_4_1.norm_lt_specialParameter hq N
  have ha := Entry_3_4_1.specialParameter_norm_lt_one hq N
  have ha0 : Entry_3_4_1.specialParameter q N ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))
  have hsource : Entry_3_4_2.sourceDomain
      (Entry_3_4_1.specialParameter q N) q := ⟨hq, ha0⟩
  have hden := entry342_denominatorAdmissible_of_norm_between hq0 hqa ha
  have hprod := entry342_watsonCauchyProductRegular_of_norm_between
    hq0 hqa ha (Entry_3_4_1.specialParameter_ne_one hq N)
  exact Entry_3_4_2.statement_of_products_all hsource hden hprod

/-- Equation (3.4.7) is direct at the degenerate base. -/
@[simp] theorem statement_zero344 : statement 0 := by
  simp [statement, leftSeries, term]

/-- Ramanujan's equation (3.4.7) holds throughout the open unit disk.  The
proof approaches `a=1` through regular Entry 3.4.2 parameters, applies
Tannery's theorem to both unilateral series, and uses a once-shifted Jacobi
product to pass the complete quotient to the endpoint. -/
theorem statement_of_chapterDomain {q : ℂ} (hq : chapterDomain q) :
    statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero344
  have hfirst := tendsto_entry342_firstSeries_specialParameter hq
  have hsecond := tendsto_entry342_secondSeries_specialParameter hq
  have hleft := hfirst.sub hsecond
  have hright := tendsto_sourceQuotient_specialParameter hq hq0
  have hleftAsRight : Tendsto
      (fun N : ℕ =>
        Entry_3_4_2.sourceNumerator (Entry_3_4_1.specialParameter q N) q /
          Entry_3_4_2.sourceProductDenominator
            (Entry_3_4_1.specialParameter q N) q)
      atTop
      (nhds (Entry_3_4_2.firstSeries 1 q -
        Entry_3_4_2.secondSeries 1 q)) := by
    apply hleft.congr'
    apply Eventually.of_forall
    intro N
    exact entry342_statement_specialParameter hq hq0 N
  have hendpoint :
      Entry_3_4_2.firstSeries 1 q - Entry_3_4_2.secondSeries 1 q =
        Entry_3_4_2.sourceNumerator 1 q /
          Entry_3_4_2.sourceProductDenominator 1 q :=
    tendsto_nhds_unique hleftAsRight hright
  unfold statement
  rw [leftSeries_eq_entry342_firstSeries]
  calc
    Entry_3_4_2.firstSeries 1 q =
        Entry_3_4_2.firstSeries 1 q - Entry_3_4_2.secondSeries 1 q := by simp
    _ = Entry_3_4_2.sourceNumerator 1 q /
          Entry_3_4_2.sourceProductDenominator 1 q := hendpoint
    _ = q * Chapter01.Entry_1_6_6.psi (q ^ 6) /
          Chapter01.Entry_1_6_6.psi (-q) := sourceQuotient_one344 hq

end RNotes.PartII.Chapter03.Entry_3_4_4


