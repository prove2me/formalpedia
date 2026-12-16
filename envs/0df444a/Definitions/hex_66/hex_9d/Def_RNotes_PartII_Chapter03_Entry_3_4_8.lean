-- Prove2me | Definitions.hex_66.hex_9d.Def_RNotes_PartII_Chapter03_Entry_3_4_8
-- name    : RNotes_PartII_Chapter03_Entry_3_4_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:46:22.22626+00:00
-- url     : https://prove2.me/theorems/669d213c-472d-5c20-b8da-bddcea43ad75
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_8
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_8 of the rnote repository at ff7e780a.

import Definitions.hex_c4.hex_00.Def_RNotes_PartII_Chapter03_Entry_3_4_7_SemiFinite

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.4.8

Entry 3.4.8 (p. 15) is the specialization `b=1` of Entry 3.4.7:

```text
  sum n >= 1, (-1;q)_n (-a*q;q)_(n-1) q^n
    + 1/(1+a) * sum n >= 0,
        a^(-n) q^(n^2) / ((-q;q)_n (-q/a;q)_n)
  = (-a*q;q)_infinity / (q^2;q^2)_infinity
      * (sum n >= 0, q^(n(n+1)/2)/(1+a*q^n)
        + (1/a) * sum n >= 1,
            q^(n(n+1)/2)/(1+q^n/a)).
```

The printed assumption `a != 0` does not exclude the displayed pole at
`a=-1`, nor the finite and Lambert denominator families.  The theorem below
therefore states the identity on its literal regular locus.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_8

open RNotes

/-! ## Literal statement and regular locus -/

def printedDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ a ≠ 0

/-- Regularity of every denominator family displayed in Entry 3.4.8. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  1 + a ≠ 0 ∧
  (∀ n : ℕ, Upstream.finiteQPoch (-q / a) q n ≠ 0) ∧
  (∀ n : ℕ, 1 + a * q ^ n ≠ 0) ∧
  (∀ n : ℕ, 1 + q ^ (n + 1) / a ≠ 0)

/-- The printed domain permits the explicit factor `1/(1+a)` to have zero
denominator. -/
theorem printedDomain_allows_zero_one_add_a :
    printedDomain (-1) 0 ∧ 1 + (-1 : ℂ) = 0 := by
  norm_num [printedDomain]

/-- The first printed sum, reindexed by `n=m+1`. -/
noncomputable def firstTerm (a q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (-1) q (m + 1) *
    Upstream.finiteQPoch (-a * q) q m * q ^ (m + 1)

noncomputable def firstSeries (a q : ℂ) : ℂ :=
  ∑' m : ℕ, firstTerm a q m

/-- The summand inside the second printed sum; the factor `1/(1+a)` is kept
outside the series exactly as in the source. -/
noncomputable def secondTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a⁻¹ ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch (-q) q n *
      Upstream.finiteQPoch (-q / a) q n)

noncomputable def secondSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondTerm a q n

noncomputable def firstLambertTerm (a q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n / (1 + a * q ^ n)

noncomputable def firstLambertSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstLambertTerm a q n

noncomputable def secondLambertTerm (a q : ℂ) (m : ℕ) : ℂ :=
  a⁻¹ * q ^ RNotesQseries.triangular (m + 1) /
    (1 + q ^ (m + 1) / a)

noncomputable def secondLambertSeries (a q : ℂ) : ℂ :=
  ∑' m : ℕ, secondLambertTerm a q m

noncomputable def sourcePrefactor (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q) q /
    qPochhammerInfinity (q ^ 2) (q ^ 2)

noncomputable def statement (a q : ℂ) : Prop :=
  firstSeries a q + (1 / (1 + a)) * secondSeries a q =
    sourcePrefactor a q *
      (firstLambertSeries a q + secondLambertSeries a q)

/-! ## Exact specialization of Entry 3.4.7 -/

theorem to_entry347_printedDomain
    {a q : ℂ} (h : printedDomain a q) :
    Entry_3_4_7.printedDomain a 1 q := by
  exact ⟨h.1, h.2, one_ne_zero⟩

theorem to_entry347_denominatorAdmissible
    {a q : ℂ} (h : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    Entry_3_4_7.DenominatorAdmissible a 1 q := by
  have honeInv : 1 + 1 / a ≠ 0 := by
    rw [show 1 + 1 / a = (1 + a) / a by
      field_simp [h.2]
      ring]
    exact div_ne_zero (by simpa [add_comm] using hden.1) h.2
  have hfirst : ∀ n : ℕ,
      Upstream.finiteQPoch (-1 / a) q (n + 1) ≠ 0 := by
    intro n
    rw [Entry_3_4_7.finiteQPoch_neg_inv_succ_shift]
    exact mul_ne_zero honeInv (hden.2.1 n)
  have hminus : ∀ n : ℕ,
      Upstream.finiteQPoch (-q / (1 : ℂ)) q n ≠ 0 := by
    intro n
    simpa using finiteQPoch_ne_zero_of_norm_lt_one (-q) q
      (by simpa using h.1) h.1 n
  have hminusInf : qPochhammerInfinity (-q / (1 : ℂ)) q ≠ 0 := by
    simpa using qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by simpa using h.1) h.1
  exact ⟨hfirst, hminus, hden.2.2.1, hden.2.2.2, hminusInf⟩

theorem firstTerm_eq_entry347_secondTerm (a q : ℂ) (m : ℕ) :
    firstTerm a q m = Entry_3_4_7.secondTerm a 1 q m := by
  simp [firstTerm, Entry_3_4_7.secondTerm, mul_comm, mul_left_comm]

theorem secondTerm_eq_entry347_firstTerm
    {a q : ℂ} (ha : a ≠ 0) (hone : 1 + a ≠ 0)
    (n : ℕ) :
    (1 / (1 + a)) * secondTerm a q n =
      Entry_3_4_7.firstTerm a 1 q n := by
  have honeInv : 1 + 1 / a ≠ 0 := by
    rw [show 1 + 1 / a = (1 + a) / a by
      field_simp [ha]
      ring]
    exact div_ne_zero (by simpa [add_comm] using hone) ha
  have hscalar :
      (1 / (1 + a)) * a⁻¹ ^ n =
        a⁻¹ ^ (n + 1) * (1 + 1 / a)⁻¹ := by
    rw [show 1 + 1 / a = (1 + a) / a by
      field_simp [ha]
      ring]
    rw [inv_div, pow_succ]
    field_simp [ha, hone]
  calc
    (1 / (1 + a)) * secondTerm a q n =
        ((1 / (1 + a)) * a⁻¹ ^ n) * q ^ (n ^ 2) /
          (Upstream.finiteQPoch (-q) q n *
            Upstream.finiteQPoch (-q / a) q n) := by
              rw [secondTerm]
              ring
    _ = (a⁻¹ ^ (n + 1) * (1 + 1 / a)⁻¹) * q ^ (n ^ 2) /
          (Upstream.finiteQPoch (-q) q n *
            Upstream.finiteQPoch (-q / a) q n) := by rw [hscalar]
    _ = Entry_3_4_7.firstTerm a 1 q n := by
      rw [Entry_3_4_7.firstTerm,
        Entry_3_4_7.finiteQPoch_neg_inv_succ_shift]
      simp only [inv_one, one_pow, mul_one, div_eq_mul_inv, mul_inv_rev]
      ring

theorem firstSeries_eq_entry347_secondSeries (a q : ℂ) :
    firstSeries a q = Entry_3_4_7.secondSeries a 1 q := by
  rw [firstSeries, Entry_3_4_7.secondSeries]
  exact tsum_congr (firstTerm_eq_entry347_secondTerm a q)

theorem scaledSecondSeries_eq_entry347_firstSeries
    {a q : ℂ} (h : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    (1 / (1 + a)) * secondSeries a q =
      Entry_3_4_7.firstSeries a 1 q := by
  rw [secondSeries, Entry_3_4_7.firstSeries, ← tsum_mul_left]
  exact tsum_congr (secondTerm_eq_entry347_firstTerm
    h.2 hden.1)

theorem firstLambertSeries_eq_entry347 (a q : ℂ) :
    firstLambertSeries a q = Entry_3_4_7.firstLambertSeries a 1 q := by
  rw [firstLambertSeries, Entry_3_4_7.firstLambertSeries]
  apply tsum_congr
  intro n
  simp [firstLambertTerm, Entry_3_4_7.firstLambertTerm]

theorem secondLambertSeries_eq_entry347 (a q : ℂ) :
    secondLambertSeries a q = Entry_3_4_7.secondLambertSeries a 1 q := by
  rw [secondLambertSeries, Entry_3_4_7.secondLambertSeries]
  apply tsum_congr
  intro m
  simp [secondLambertTerm, Entry_3_4_7.secondLambertTerm]

theorem sourcePrefactor_eq_entry347
    {a q : ℂ} (h : printedDomain a q) :
    sourcePrefactor a q = Entry_3_4_7.sourcePrefactor a 1 q := by
  have hsign := qPochhammerInfinity_mul_neg q q h.1
  rw [sourcePrefactor, Entry_3_4_7.sourcePrefactor]
  simp only [div_one]
  rw [hsign]

/-- Entry 3.4.8 is exactly the regular `b=1` specialization of Entry 3.4.7. -/
theorem specializationBridges
    {a q : ℂ} (h : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    firstSeries a q = Entry_3_4_7.secondSeries a 1 q ∧
    (1 / (1 + a)) * secondSeries a q =
      Entry_3_4_7.firstSeries a 1 q ∧
    sourcePrefactor a q = Entry_3_4_7.sourcePrefactor a 1 q ∧
    firstLambertSeries a q = Entry_3_4_7.firstLambertSeries a 1 q ∧
    secondLambertSeries a q = Entry_3_4_7.secondLambertSeries a 1 q := by
  exact ⟨firstSeries_eq_entry347_secondSeries a q,
    scaledSecondSeries_eq_entry347_firstSeries h hden,
    sourcePrefactor_eq_entry347 h,
    firstLambertSeries_eq_entry347 a q,
    secondLambertSeries_eq_entry347 a q⟩

/-- Entry 3.4.8 on its corrected regular locus. -/
theorem regularLocusIdentity
    {a q : ℂ} (h : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    statement a q := by
  have h347 := Entry_3_4_7.regularLocusIdentity
    (to_entry347_printedDomain h)
    (to_entry347_denominatorAdmissible h hden)
  unfold statement
  rw [firstSeries_eq_entry347_secondSeries,
    scaledSecondSeries_eq_entry347_firstSeries h hden,
    sourcePrefactor_eq_entry347 h,
    firstLambertSeries_eq_entry347,
    secondLambertSeries_eq_entry347]
  rw [Entry_3_4_7.statement] at h347
  simpa [add_comm] using h347

end RNotes.PartII.Chapter03.Entry_3_4_8


