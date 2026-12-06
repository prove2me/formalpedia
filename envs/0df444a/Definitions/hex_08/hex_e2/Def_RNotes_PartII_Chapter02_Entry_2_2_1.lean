-- Prove2me | Definitions.hex_08.hex_e2.Def_RNotes_PartII_Chapter02_Entry_2_2_1
-- name    : RNotes_PartII_Chapter02_Entry_2_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:12:44.637054+00:00
-- url     : https://prove2.me/theorems/08e2326a-180b-5be8-8ba6-6c537aa75530
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_2_1
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_2_1 of the rnote repository at 10f18208.

import Definitions.hex_ee.hex_09.Def_RNotes_PartII_Chapter02_SearsThomae
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 2.2.1

Entry 2.2.1, notebook page 1, printed page 45, and one-based Chapter 2 PDF
page 1, states

```text
  sum n>=0 (-q;q)_(2n) q^n /
      ((a*q;q^2)_(n+1) (q/a;q^2)_(n+1))
    =
  sum n>=0 (-q/a;q)_(2n) a^n q^n /
      ((q;q^2)_(n+1) (q/a;q^2)_(n+1)).
```

The chapter assumes `|q|<1`, and the entry prints `0<|a*q|<1`.  These
conditions do not exclude a pole: at `a=q=1/2`, the common factor
`(q/a;q^2)_(n+1)` starts with `1-q/a=0`.  The corrected domain therefore
adds finite denominator admissibility for `q/a`; the other displayed
denominators are automatically regular because their parameters have norm
less than one.

The proof follows the source's indicated route.  We specialize the
Sears--Thomae transformation at base `Q=q^2` and

```text
  (A,B,C,D,E) = (q^2,-q,-q^2,q^3/a,a*q^3).
```

Splitting even and odd factors identifies the two length-`2n` numerators.
Splitting the initial factors of the three length-`n+1` denominators turns
the infinite-product prefactor into `(1-a*q)/(1-q)`.  All cancellations are
performed under explicit nonvanishing hypotheses.
-/

namespace RNotes.PartII.Chapter02.Entry_2_2_1

open RNotes
open SearsThomae

/-! ## Source statement and repaired domain -/

/-- The chapter condition and the local inequality printed with the entry. -/
def printedDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ 0 < ‖a * q‖ ∧ ‖a * q‖ < 1

/-- The one denominator condition missing from the printed domain. -/
def CorrectedDomain (a q : ℂ) : Prop :=
  printedDomain a q ∧ DenominatorAdmissible (q / a) (q ^ 2)

/-- The left summand exactly as printed. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) q (2 * n) * q ^ n /
    (RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) *
      RNotes.Upstream.finiteQPoch (q / a) (q ^ 2) (n + 1))

/-- The left series of Entry 2.2.1. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The right summand exactly as printed. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q / a) q (2 * n) * a ^ n * q ^ n /
    (RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) *
      RNotes.Upstream.finiteQPoch (q / a) (q ^ 2) (n + 1))

/-- The right series of Entry 2.2.1. -/
noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- The repaired analytic statement. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  leftSeries a q = rightSeries a q

/-- The printed inequalities admit a zero common denominator.  The witness
`a=q=1/2` is the defect recorded in `ERRATA.md`. -/
theorem printedDomain_does_not_imply_denominator_regular :
    ∃ a q : ℂ, printedDomain a q ∧
      RNotes.Upstream.finiteQPoch (q / a) (q ^ 2) 1 = 0 := by
  refine ⟨(1 / 2 : ℂ), (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [printedDomain, Complex.norm_real]
  · norm_num [RNotes.Upstream.finiteQPoch]

/-! ## Consequences of the corrected domain -/

/-- Positivity of `|a*q|` forces both parameters to be nonzero.  These are
the only inverses needed by the Sears specialization. -/
theorem parameter_ne_zero (a q : ℂ) (h : CorrectedDomain a q) :
    a ≠ 0 ∧ q ≠ 0 := by
  have haq : a * q ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt h.1.2.1)
  exact ⟨fun ha => haq (by simp [ha]), fun hq => haq (by simp [hq])⟩

/-- Squaring the chapter base preserves the open-unit-disk condition, so all
base-`q^2` products used by Sears--Thomae converge. -/
theorem squaredBaseDomain (a q : ℂ) (h : CorrectedDomain a q) :
    BaseDomain (q ^ 2) := by
  rw [BaseDomain, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) h.1.1 (by norm_num)

/-- The printed bound `|a*q|<1` rules out zeros in the first left denominator
family; no additional regularity hypothesis is needed for it. -/
theorem aq_admissible (a q : ℂ) (h : CorrectedDomain a q) :
    DenominatorAdmissible (a * q) (q ^ 2) := by
  intro n
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (a * q) (q ^ 2) h.1.2.2 (squaredBaseDomain a q h) n

/-- The chapter bound `|q|<1` rules out zeros in the ordinary base parameter
that becomes the first right denominator family. -/
theorem q_admissible (a q : ℂ) (h : CorrectedDomain a q) :
    DenominatorAdmissible q (q ^ 2) := by
  intro n
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) h.1.1 (squaredBaseDomain a q h) n

/-- Admissibility of the missing common denominator is stable under one
base-`q^2` shift, producing the lower Sears parameter `q^3/a`. -/
theorem qCubed_div_a_admissible (a q : ℂ) (h : CorrectedDomain a q) :
    DenominatorAdmissible (q ^ 3 / a) (q ^ 2) := by
  have hshift := finiteQPoch_shift_ne_zero (q / a) (q ^ 2) h.2
  have hparameter : (q / a) * q ^ 2 = q ^ 3 / a := by ring
  first | exact hshift | (have hsimpa_aux := hshift; simp [hparameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hshift; simp [hparameter] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta hparameter; simpa [hparameter] using hshift) | simpa [hparameter] using hshift

/-- Shifting the automatically regular parameter `a*q` produces the second
lower Sears parameter `a*q^3`. -/
theorem aqCubed_admissible (a q : ℂ) (h : CorrectedDomain a q) :
    DenominatorAdmissible (a * q ^ 3) (q ^ 2) := by
  have hshift := finiteQPoch_shift_ne_zero (a * q) (q ^ 2)
    (aq_admissible a q h)
  have hparameter : (a * q) * q ^ 2 = a * q ^ 3 := by ring
  first | exact hshift | (have hsimpa_aux := hshift; simp [hparameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hshift; simp [hparameter] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta hparameter; simpa [hparameter] using hshift) | simpa [hparameter] using hshift

/-- Shifting the automatically regular parameter `q` produces the transformed
lower parameter `q^3`. -/
theorem qCubed_admissible (a q : ℂ) (h : CorrectedDomain a q) :
    DenominatorAdmissible (q ^ 3) (q ^ 2) := by
  have hshift := finiteQPoch_shift_ne_zero q (q ^ 2)
    (q_admissible a q h)
  have hparameter : q * q ^ 2 = q ^ 3 := by ring
  first | exact hshift | (have hsimpa_aux := hshift; simp [hparameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hshift; simp [hparameter] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta hparameter; simpa [hparameter] using hshift) | simpa [hparameter] using hshift

/-! ## The source specialization of Sears--Thomae -/

/-- Under the Entry 2.2.1 substitution, equation (2.1.1) reduces to this
single finite-factor relation between two ordinary `3phi2` series. -/
theorem searsSpecialization (a q : ℂ) (h : CorrectedDomain a q) :
    (1 - q) *
        threePhiTwo (q ^ 2) (-q) (-(q ^ 2))
          (q ^ 3 / a) (a * q ^ 3) (q ^ 2) q =
      (1 - a * q) *
        threePhiTwo (q ^ 2) (-(q ^ 2) / a) (-q / a)
          (q ^ 3 / a) (q ^ 3) (q ^ 2) (a * q) := by
  rcases parameter_ne_zero a q h with ⟨ha0, hq0⟩
  have hQ := squaredBaseDomain a q h
  have hA0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hB0 : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hC0 : -(q ^ 2) ≠ 0 := neg_ne_zero.mpr hA0
  have hD0 : q ^ 3 / a ≠ 0 := div_ne_zero (pow_ne_zero 3 hq0) ha0
  have hE0 : a * q ^ 3 ≠ 0 := mul_ne_zero ha0 (pow_ne_zero 3 hq0)
  have hbalance :
      q = (q ^ 3 / a) * (a * q ^ 3) /
        ((q ^ 2) * (-q) * (-(q ^ 2))) := by
    field_simp [ha0, hq0]
  have hA : ‖q ^ 2‖ < 1 := hQ
  have hEA : ‖(a * q ^ 3) / (q ^ 2)‖ < 1 := by
    have heq : (a * q ^ 3) / (q ^ 2) = a * q := by
      field_simp [hq0]
    rw [heq]
    exact h.1.2.2
  have hDEBC :
      (q ^ 3 / a) * (a * q ^ 3) / ((-q) * (-(q ^ 2))) = q ^ 3 := by
    field_simp [ha0, hq0]
  have hDB : (q ^ 3 / a) / (-q) = -(q ^ 2) / a := by
    field_simp [ha0, hq0]
  have hDC : (q ^ 3 / a) / (-(q ^ 2)) = -q / a := by
    field_simp [ha0, hq0]
  have hEAeq : (a * q ^ 3) / (q ^ 2) = a * q := by
    field_simp [hq0]
  have hsears := searsThomae_crossMultiplied
    (q ^ 2) (-q) (-(q ^ 2)) (q ^ 3 / a) (a * q ^ 3)
      (q ^ 2) q hQ hA0 hB0 hC0 hD0 hE0 hbalance h.1.1 hA hEA
      (qCubed_div_a_admissible a q h) (aqCubed_admissible a q h) (by
        rw [hDEBC]
        exact qCubed_admissible a q h)
  rw [hEAeq, hDEBC, hDB, hDC] at hsears
  have hqsplit := qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hQ 1
  have hqsplit' :
      qPochhammerInfinity q (q ^ 2) =
        (1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2) := by
    rw [show q * (q ^ 2) ^ 1 = q ^ 3 by ring] at hqsplit
    simpa [RNotes.Upstream.finiteQPoch] using hqsplit
  have haqsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * q) (q ^ 2) hQ 1
  have haqsplit' :
      qPochhammerInfinity (a * q) (q ^ 2) =
        (1 - a * q) * qPochhammerInfinity (a * q ^ 3) (q ^ 2) := by
    rw [show (a * q) * (q ^ 2) ^ 1 = a * q ^ 3 by ring] at haqsplit
    simpa [RNotes.Upstream.finiteQPoch] using haqsplit
  rw [hqsplit', haqsplit'] at hsears
  have hEinf : qPochhammerInfinity (a * q ^ 3) (q ^ 2) ≠ 0 :=
    infinitePochhammer_ne_zero (a * q ^ 3) (q ^ 2) hQ
      (aqCubed_admissible a q h)
  have hQ3inf : qPochhammerInfinity (q ^ 3) (q ^ 2) ≠ 0 :=
    infinitePochhammer_ne_zero (q ^ 3) (q ^ 2) hQ
      (qCubed_admissible a q h)
  apply mul_left_cancel₀ (mul_ne_zero hEinf hQ3inf)
  calc
    (qPochhammerInfinity (a * q ^ 3) (q ^ 2) *
          qPochhammerInfinity (q ^ 3) (q ^ 2)) *
        ((1 - q) *
          threePhiTwo (q ^ 2) (-q) (-(q ^ 2))
            (q ^ 3 / a) (a * q ^ 3) (q ^ 2) q) =
      qPochhammerInfinity (a * q ^ 3) (q ^ 2) *
        ((1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2)) *
          threePhiTwo (q ^ 2) (-q) (-(q ^ 2))
            (q ^ 3 / a) (a * q ^ 3) (q ^ 2) q := by ring
    _ = (1 - a * q) * qPochhammerInfinity (a * q ^ 3) (q ^ 2) *
        qPochhammerInfinity (q ^ 3) (q ^ 2) *
          threePhiTwo (q ^ 2) (-(q ^ 2) / a) (-q / a)
            (q ^ 3 / a) (q ^ 3) (q ^ 2) (a * q) := hsears
    _ = (qPochhammerInfinity (a * q ^ 3) (q ^ 2) *
          qPochhammerInfinity (q ^ 3) (q ^ 2)) *
        ((1 - a * q) *
          threePhiTwo (q ^ 2) (-(q ^ 2) / a) (-q / a)
            (q ^ 3 / a) (q ^ 3) (q ^ 2) (a * q)) := by ring

/-! ## Finite-factor identification of the printed sums -/

/-- A length-`n+1` product is its initial factor times the length-`n`
product with parameter shifted by the base. -/
theorem finitePochhammer_succ_eq_initial_mul_shift
    (x Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x Q (n + 1) =
      (1 - x) * RNotes.Upstream.finiteQPoch (x * Q) Q n := by
  rw [RNotes.Upstream.finiteQPoch_succ]
  have hshift := finiteQPoch_parameter_shift x Q n
  calc
    RNotes.Upstream.finiteQPoch x Q n * (1 - x * Q ^ n) =
        (1 - x * Q ^ n) * RNotes.Upstream.finiteQPoch x Q n := by ring
    _ = (1 - x) * RNotes.Upstream.finiteQPoch (x * Q) Q n := hshift.symm

/-- After clearing the two initial denominator factors, the printed left
summand is exactly the specialized Sears `3phi2` summand.  The even--odd split
is the mechanism that joins `(-q;q^2)_n` and `(-q^2;q^2)_n`. -/
theorem leftTerm_to_threePhiTwoTerm (a q : ℂ) (n : ℕ)
    (h : CorrectedDomain a q) :
    (1 - a * q) * (1 - q / a) * leftTerm a q n =
      threePhiTwoTerm (q ^ 2) (-q) (-(q ^ 2))
        (q ^ 3 / a) (a * q ^ 3) (q ^ 2) q n := by
  have haq := aq_admissible a q h
  have hqa := h.2
  have hD := qCubed_div_a_admissible a q h
  have hE := aqCubed_admissible a q h
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2)
    (squaredBaseDomain a q h) n
  have hAQ : (a * q) * q ^ 2 = a * q ^ 3 := by ring
  have hQA : (q / a) * q ^ 2 = q ^ 3 / a := by ring
  have hOneAQ : 1 - a * q ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using haq 1
  have hOneQA : 1 - q / a ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using hqa 1
  rw [leftTerm, threePhiTwoTerm,
    SearsThomae.finitePochhammer_even_odd (-q) q n,
    finitePochhammer_succ_eq_initial_mul_shift,
    finitePochhammer_succ_eq_initial_mul_shift, hAQ, hQA]
  field_simp [hOneAQ, hOneQA, hD n, hE n, hEuler]

/-- The analogous even--odd split identifies the printed right summand with
the transformed Sears `3phi2` summand after clearing its initial factors. -/
theorem rightTerm_to_threePhiTwoTerm (a q : ℂ) (n : ℕ)
    (h : CorrectedDomain a q) :
    (1 - q) * (1 - q / a) * rightTerm a q n =
      threePhiTwoTerm (q ^ 2) (-(q ^ 2) / a) (-q / a)
        (q ^ 3 / a) (q ^ 3) (q ^ 2) (a * q) n := by
  have hq := q_admissible a q h
  have hqa := h.2
  have hD := qCubed_div_a_admissible a q h
  have hQ3 := qCubed_admissible a q h
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2)
    (squaredBaseDomain a q h) n
  have hQshift : q * q ^ 2 = q ^ 3 := by ring
  have hQA : (q / a) * q ^ 2 = q ^ 3 / a := by ring
  have hodd : (-q / a) * q = -(q ^ 2) / a := by ring
  have hOneQ : 1 - q ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using hq 1
  have hOneQA : 1 - q / a ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using hqa 1
  have hAminusQ : a - q ≠ 0 := by
    intro hzero
    apply hOneQA
    have ha0 := (parameter_ne_zero a q h).1
    field_simp [ha0]
    simpa using hzero
  rw [rightTerm, threePhiTwoTerm,
    SearsThomae.finitePochhammer_even_odd (-q / a) q n,
    finitePochhammer_succ_eq_initial_mul_shift,
    finitePochhammer_succ_eq_initial_mul_shift, hQshift, hQA, hodd]
  field_simp [hOneQ, hOneQA, hAminusQ, hD n, hQ3 n, hEuler,
    (parameter_ne_zero a q h).1]
  ring

/-- The repaired domain gives genuine absolute convergence of the printed
left series, not merely a value of Lean's totalized `tsum`.  After clearing
its two nonzero initial factors, it is a convergent `3phi2`. -/
theorem leftTerm_summable (a q : ℂ) (h : CorrectedDomain a q) :
    Summable (leftTerm a q) := by
  have hthree :
      Summable (threePhiTwoTerm (q ^ 2) (-q) (-(q ^ 2))
        (q ^ 3 / a) (a * q ^ 3) (q ^ 2) q) :=
    threePhiTwo_summable _ _ _ _ _ _ _ ⟨squaredBaseDomain a q h, h.1.1,
      qCubed_div_a_admissible a q h, aqCubed_admissible a q h⟩
  have hscaled : Summable
      (fun n : ℕ => ((1 - a * q) * (1 - q / a)) * leftTerm a q n) :=
    hthree.congr fun n => by
      simpa [mul_assoc] using (leftTerm_to_threePhiTwoTerm a q n h).symm
  have hfactor : (1 - a * q) * (1 - q / a) ≠ 0 := by
    apply mul_ne_zero
    · simpa [RNotes.Upstream.finiteQPoch] using aq_admissible a q h 1
    · simpa [RNotes.Upstream.finiteQPoch] using h.2 1
  exact (summable_mul_left_iff hfactor).mp hscaled

/-- The same argument proves absolute convergence of the printed right
series: its cleared summands form the transformed convergent `3phi2`. -/
theorem rightTerm_summable (a q : ℂ) (h : CorrectedDomain a q) :
    Summable (rightTerm a q) := by
  have hthree :
      Summable (threePhiTwoTerm (q ^ 2) (-(q ^ 2) / a) (-q / a)
        (q ^ 3 / a) (q ^ 3) (q ^ 2) (a * q)) :=
    threePhiTwo_summable _ _ _ _ _ _ _ ⟨squaredBaseDomain a q h, h.1.2.2,
      qCubed_div_a_admissible a q h, qCubed_admissible a q h⟩
  have hscaled : Summable
      (fun n : ℕ => ((1 - q) * (1 - q / a)) * rightTerm a q n) :=
    hthree.congr fun n => by
      simpa [mul_assoc] using (rightTerm_to_threePhiTwoTerm a q n h).symm
  have hfactor : (1 - q) * (1 - q / a) ≠ 0 := by
    apply mul_ne_zero
    · simpa [RNotes.Upstream.finiteQPoch] using q_admissible a q h 1
    · simpa [RNotes.Upstream.finiteQPoch] using h.2 1
  exact (summable_mul_left_iff hfactor).mp hscaled

/-- Summing the termwise left identification converts the printed left series
into the first specialized `3phi2`. -/
theorem leftSeries_to_threePhiTwo (a q : ℂ) (h : CorrectedDomain a q) :
    (1 - a * q) * (1 - q / a) * leftSeries a q =
      threePhiTwo (q ^ 2) (-q) (-(q ^ 2))
        (q ^ 3 / a) (a * q ^ 3) (q ^ 2) q := by
  rw [leftSeries, threePhiTwo]
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro n
  exact leftTerm_to_threePhiTwoTerm a q n h

/-- Summing the termwise right identification converts the printed right
series into the transformed specialized `3phi2`. -/
theorem rightSeries_to_threePhiTwo (a q : ℂ) (h : CorrectedDomain a q) :
    (1 - q) * (1 - q / a) * rightSeries a q =
      threePhiTwo (q ^ 2) (-(q ^ 2) / a) (-q / a)
        (q ^ 3 / a) (q ^ 3) (q ^ 2) (a * q) := by
  rw [rightSeries, threePhiTwo]
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro n
  exact rightTerm_to_threePhiTwoTerm a q n h

/-- Entry 2.2.1 on the repaired domain.  The proof consists only of the
Sears--Thomae specialization and the finite even/odd and initial-factor
splittings documented above. -/
theorem correctedIdentity (a q : ℂ) (h : CorrectedDomain a q) :
    correctedStatement a q := by
  have hsears := searsSpecialization a q h
  rw [← leftSeries_to_threePhiTwo a q h,
    ← rightSeries_to_threePhiTwo a q h] at hsears
  have hOneQ : 1 - q ≠ 0 := by
    intro hzero
    have hqone : q = 1 := (sub_eq_zero.mp hzero).symm
    have hqnorm := h.1.1
    rw [hqone] at hqnorm
    norm_num at hqnorm
  have hOneAQ : 1 - a * q ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using aq_admissible a q h 1
  have hOneQA : 1 - q / a ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using h.2 1
  unfold correctedStatement
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hOneQ hOneAQ) hOneQA)
  calc
    ((1 - q) * (1 - a * q) * (1 - q / a)) * leftSeries a q =
        (1 - q) *
          ((1 - a * q) * (1 - q / a) * leftSeries a q) := by ring
    _ = (1 - a * q) *
          ((1 - q) * (1 - q / a) * rightSeries a q) := hsears
    _ = ((1 - q) * (1 - a * q) * (1 - q / a)) * rightSeries a q := by
      ring

end RNotes.PartII.Chapter02.Entry_2_2_1


