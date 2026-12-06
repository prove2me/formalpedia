-- Prove2me | Definitions.hex_92.hex_0e.Def_RNotes_PartII_Chapter01_Entry_1_7_10
-- name    : RNotes_PartII_Chapter01_Entry_1_7_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:22:44.593465+00:00
-- url     : https://prove2.me/theorems/920e4856-0b30-50a6-b00e-52e48c7102be
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_10
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_10 of the rnote repository at 10f18208.

import Definitions.hex_de.hex_a5.Def_RNotes_PartII_Chapter01_Entry_1_7_9

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.10

Entry 1.7.10, notebook page 3 and printed page 36, states

    sum n>=0 (-1)^n (q;q^2)_n q^(n^2) /
        (q^2;q^2)_n^2 = 1/psi(q).

The printed proof takes an infinite-parameter limit in q-Gauss.  The book
also records a later observation of Berndt--Kim--Yee: Entry 1.3.2, after
`q -> q^2`, `b=1`, and `a=-1/q`, gives this identity directly.  We formalize
that second route.  Its finite product algebra is explicit, and it avoids
introducing a new limit at infinity.  The final product simplification uses
the elementary Gauss product for `psi` already proved in Entry 1.6.6.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_10

open RNotes
open scoped Topology

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left of Entry 1.7.10.  The final denominator
is a square, not a q-Pochhammer symbol of length `2n`. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
      q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ^ 2

/-- The series printed on the left of Entry 1.7.10. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.10 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = 1 / Entry_1_6_6.psi q

/-- Squaring the base preserves the chapter domain. -/
theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/-- The denominator in the specialized Entry 1.3.2 series is admissible. -/
theorem entry132DenominatorAdmissible (q : ℂ) (hq : chapterDomain q) :
    Entry_1_3_2.DenominatorAdmissible 1 (q ^ 2) := by
  intro n
  simpa using finiteEulerPochhammer_ne_zero (q ^ 2) (norm_sq_lt_one q hq) n

/-- The powers introduced by `a=-1/q` cancel against the triangular power
from Entry 1.3.2. -/
theorem inverse_triangular_power (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (-q⁻¹) ^ n * (q ^ 2) ^ RNotesQseries.triangular n =
      (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
  rw [neg_pow, inv_pow, ← pow_mul]
  have htri := RNotesQseries.two_mul_triangular n
  rw [htri]
  have hexponent : n * (n + 1) = n ^ 2 + n := by ring
  rw [hexponent, pow_add]
  field_simp [pow_ne_zero n hq0]

/-- The polynomial numerator in Entry 1.3.2 becomes exactly the numerator
printed in Entry 1.7.10. -/
theorem specializedNumerator (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    Entry_1_3_2.scaledFinitePoch (-q⁻¹) 1 (q ^ 2) n *
        (q ^ 2) ^ RNotesQseries.triangular n =
      (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
        q ^ (n ^ 2) := by
  have ha : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq0)
  have hscaled :=
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      (-q⁻¹) 1 (q ^ 2) ha n
  have hratio : -(1 : ℂ) / (-q⁻¹) = q := by
    field_simp [hq0]
  rw [hratio] at hscaled
  rw [← hscaled]
  calc
    RNotes.Upstream.finiteQPoch q (q ^ 2) n * (-q⁻¹) ^ n *
          (q ^ 2) ^ RNotesQseries.triangular n =
        RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          ((-q⁻¹) ^ n *
            (q ^ 2) ^ RNotesQseries.triangular n) := by ring
    _ = RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          ((-1 : ℂ) ^ n * q ^ (n ^ 2)) := by
      rw [inverse_triangular_power q hq0 n]
    _ = (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          q ^ (n ^ 2) := by ring

/-- Termwise identification with the Berndt--Kim--Yee specialization of
Entry 1.3.2. -/
theorem leftTerm_eq_entry132 (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    leftTerm q n =
      Entry_1_3_2.extendedTerm (-q⁻¹) 1 (q ^ 2) n := by
  unfold leftTerm Entry_1_3_2.extendedTerm
  rw [specializedNumerator q hq0 n]
  ring_nf

/-- Series-level identification with Entry 1.3.2. -/
theorem leftSeries_eq_entry132 (q : ℂ) (hq0 : q ≠ 0) :
    leftSeries q = Entry_1_3_2.series (-q⁻¹) 1 (q ^ 2) := by
  rw [leftSeries, Entry_1_3_2.series]
  exact tsum_congr (leftTerm_eq_entry132 q hq0)

/-- The direct Entry 1.3.2 specialization evaluates the source series as a
quotient of two infinite products. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q =
      qPochhammerInfinity q (q ^ 2) /
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hcross := Entry_1_3_2.removableExtension
    (-q⁻¹) 1 (q ^ 2) (norm_sq_lt_one q hq)
      (entry132DenominatorAdmissible q hq)
  rw [Entry_1_3_2.crossMultipliedStatement] at hcross
  have hleftParameter : -(-q⁻¹) * (q ^ 2) = q := by
    field_simp [hq0]
  have hrightParameter : (1 : ℂ) * (q ^ 2) = q ^ 2 := by ring
  rw [hleftParameter, hrightParameter] at hcross
  rw [leftSeries_eq_entry132 q hq0]
  exact (eq_div_iff
    (eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq))).2
      (by simpa [mul_comm] using hcross.symm)

/-- At `q=0`, only the zeroth source summand survives. -/
theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsquare : 0 < n ^ 2 := pow_pos hnpos 2
    have hpow : (0 : ℂ) ^ (n ^ 2) = 0 := zero_pow (Nat.ne_of_gt hsquare)
    unfold leftTerm
    rw [hpow]
    ring

/-- The exact alternative source architecture noted after Entry 1.7.10:
specialize Entry 1.3.2 and then simplify its product quotient. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q = Entry_1_3_2.series (-q⁻¹) 1 (q ^ 2) ∧
      qPochhammerInfinity q (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Entry_1_3_2.series (-q⁻¹) 1 (q ^ 2) := by
  constructor
  · exact leftSeries_eq_entry132 q hq0
  · have hcross := Entry_1_3_2.removableExtension
      (-q⁻¹) 1 (q ^ 2) (norm_sq_lt_one q hq)
        (entry132DenominatorAdmissible q hq)
    rw [Entry_1_3_2.crossMultipliedStatement] at hcross
    have hleftParameter : -(-q⁻¹) * (q ^ 2) = q := by
      field_simp [hq0]
    rw [hleftParameter] at hcross
    simpa using hcross

/-- Entry 1.7.10 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    rw [statement, leftSeries_zero,
      Entry_1_6_6.psi_eq_gaussProduct 0 (by norm_num [Entry_1_6_6.chapterDomain])]
    simp [qPochhammerInfinity, qPochhammerFactor]
  · have hsource := sourceTransformation q hq hq0
    have hpsi := Entry_1_6_6.psi_eq_gaussProduct q hq
    have hreciprocal := Entry_1_7_8.positiveOdd_mul_negativeProduct q hq
    have heuler0 := eulerPochhammerInfinity_ne_zero
      (q ^ 2) (norm_sq_lt_one q hq)
    have hneg0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
    rw [statement, hsource, hpsi]
    field_simp [heuler0, hneg0]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hreciprocal

end RNotes.PartII.Chapter01.Entry_1_7_10


