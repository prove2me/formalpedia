-- Prove2me | Definitions.hex_6d.hex_0c.Def_RNotes_PartII_Chapter06_Entry_6_4_6_Bridge
-- name    : RNotes_PartII_Chapter06_Entry_6_4_6_Bridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:21:19.263564+00:00
-- url     : https://prove2.me/theorems/6d0c28e9-31d8-5004-9bcb-3e14c5ca8705
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_6_Bridge
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_6_Bridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_6_Bridge of the rnote repository at 10f18208.

import Definitions.hex_13.hex_62.Def_RNotes_PartII_Chapter05_Entry_5_4_3
import Definitions.hex_78.hex_a5.Def_RNotes_PartII_Chapter06_Entry_6_4_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 6.4.6: bridge to Entry 5.4.3

Entry 6.4.6 and Entry 5.4.3 have the same printed coefficient rows.  The
Chapter 5 development does not assign an ordinary sum to the divergent left
row; instead it proves a finite Bailey-boundary identity and a boundary-limit
theorem.  This file identifies the Chapter 6 source-facing terms with those
Chapter 5 coefficients and transfers that rigorous boundary theorem.

In particular, no theorem below asserts `Entry_6_4_6.literalStatement`: the
connected source file already proves that its ordinary left row is divergent
at `a = 1, q = 0`.  Likewise, the source's separate Abel `t -> 1-` family is
not identified here with the Bailey-boundary regularization; such an
equivalence would require an additional analytic theorem.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_6_Bridge

open RNotes
open scoped BigOperators

noncomputable section

/-! ## Domain bridge -/

/-- The Chapter 6 printed domain is the same parameter set as the Chapter 5
source domain; only the conjunction order differs. -/
theorem printedDomain_iff_543_sourceDomain (a q : ℂ) :
    Entry_6_4_6.printedDomain a q ↔
      RNotes.PartII.Chapter05.Entry_5_4_3.sourceDomain a q := by
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

/-! ## Negative-power normalization -/

/-- Repository-standard normalization of a negative integral power.  This
uses the same `zpow_neg`/`zpow_natCast` pattern already used elsewhere in
rnote and needs no extra typeclass or invertibility wrapper for `ℂ`. -/
private theorem zpow_neg_nat_eq_inv_pow (z : ℂ) (n : ℕ) :
    z ^ (-(n : ℤ)) = z⁻¹ ^ n := by
  simp [zpow_neg, zpow_natCast, inv_pow]

/-- The precise negative exponent appearing in Entry 6.4.6. -/
private theorem zpow_neg_succ_eq_inv_pow (a : ℂ) (n : ℕ) :
    a ^ (-(n : ℤ) - 1) = (a⁻¹) ^ (n + 1) := by
  have h : -(n : ℤ) - 1 = -(((n + 1 : ℕ) : ℤ)) := by
    omega
  rw [h]
  exact zpow_neg_nat_eq_inv_pow a (n + 1)

/-! ## Printed-term bridges -/

/-- Entry 5.4.3 includes the source prefactor in each printed left
coefficient, while Entry 6.4.6 keeps it outside the series. -/
theorem prefactor_mul_literalLeftTerm_eq_543
    (a q : ℂ) (n : ℕ) :
    (1 + 1 / a) * Entry_6_4_6.literalLeftTerm a q n =
      RNotes.PartII.Chapter05.Entry_5_4_3.printedLeftTerm a q n := by
  simp only [Entry_6_4_6.literalLeftTerm,
    RNotes.PartII.Chapter05.Entry_5_4_3.printedLeftTerm, neg_div]

/-- The right coefficients are literally the same after converting the
negative integral power to a natural power of the inverse. -/
theorem literalRightTerm_eq_543 (a q : ℂ) (n : ℕ) :
    Entry_6_4_6.literalRightTerm a q n =
      RNotes.PartII.Chapter05.Entry_5_4_3.printedRightTerm a q n := by
  simp only [Entry_6_4_6.literalRightTerm,
    RNotes.PartII.Chapter05.Entry_5_4_3.printedRightTerm,
    zpow_neg_succ_eq_inv_pow, RNotesQseries.triangular]

/-- The totalized Chapter 6 left `tsum`, after multiplication by the printed
prefactor, is the totalized `tsum` of the Chapter 5 printed coefficients.
This is an equality of Lean's totalized values, not a convergence claim. -/
theorem prefactor_mul_literalLeftSeries_eq_543_tsum (a q : ℂ) :
    (1 + 1 / a) * Entry_6_4_6.literalLeftSeries a q =
      ∑' n : ℕ,
        RNotes.PartII.Chapter05.Entry_5_4_3.printedLeftTerm a q n := by
  rw [Entry_6_4_6.literalLeftSeries, ← tsum_mul_left]
  exact tsum_congr (prefactor_mul_literalLeftTerm_eq_543 a q)

/-- The Chapter 6 right series is exactly the absolutely summable right row
from Entry 5.4.3. -/
theorem literalRightSeries_eq_543 (a q : ℂ) :
    Entry_6_4_6.literalRightSeries a q =
      ∑' n : ℕ,
        RNotes.PartII.Chapter05.Entry_5_4_3.printedRightTerm a q n := by
  rw [Entry_6_4_6.literalRightSeries]
  exact tsum_congr (literalRightTerm_eq_543 a q)

/-- The Chapter 6 right row is absolutely summable on the chapter disk. -/
theorem literalRightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Entry_6_4_6.literalRightTerm a q) := by
  have hs :=
    RNotes.PartII.Chapter05.Entry_5_4_3.printedRightTerm_summable a q hq
  exact hs.congr fun n => (literalRightTerm_eq_543 a q n).symm

/-! ## The source Abel family at its endpoint -/

/-- At the formal endpoint `t = 1`, the source's Abel-deformed coefficient
reduces termwise to the literal divergent coefficient. -/
theorem regularizedLeftTerm_one_eq_literalLeftTerm
    (a q : ℂ) (n : ℕ) :
    Entry_6_4_6.regularizedLeftTerm a q 1 n =
      Entry_6_4_6.literalLeftTerm a q n := by
  unfold Entry_6_4_6.regularizedLeftTerm Entry_6_4_6.literalLeftTerm
  norm_num
  ring

/-- The corresponding equality of totalized endpoint `tsum` values.  This
again makes no summability assertion at `t = 1`. -/
theorem regularizedLeftSeries_one_eq_literalLeftSeries (a q : ℂ) :
    Entry_6_4_6.regularizedLeftSeries a q 1 =
      Entry_6_4_6.literalLeftSeries a q := by
  rw [Entry_6_4_6.regularizedLeftSeries,
    Entry_6_4_6.literalLeftSeries]
  exact tsum_congr (regularizedLeftTerm_one_eq_literalLeftTerm a q)

/-! ## Statement-level syntactic bridge -/

/-- The totalized version of the Entry 5.4.3 printed formula.  Entry 5.4.3
intentionally does not expose such a source theorem, because the left row is
not summable. -/
noncomputable def totalized543Statement (a q : ℂ) : Prop :=
  Entry_6_4_6.printedDomain a q →
    (∑' n : ℕ,
        RNotes.PartII.Chapter05.Entry_5_4_3.printedLeftTerm a q n) =
      (1 / 2 : ℂ) *
        (∑' n : ℕ,
          RNotes.PartII.Chapter05.Entry_5_4_3.printedRightTerm a q n)

/-- The Chapter 6 literal proposition is exactly the totalized Chapter 5
coefficient equation.  This is only a transcription bridge, not a proof of
that divergent equation. -/
theorem literalStatement_iff_543_totalized (a q : ℂ) :
    Entry_6_4_6.literalStatement a q ↔ totalized543Statement a q := by
  unfold Entry_6_4_6.literalStatement totalized543Statement
  constructor
  · intro h hdom
    have hx := h hdom
    rw [prefactor_mul_literalLeftSeries_eq_543_tsum,
      literalRightSeries_eq_543] at hx
    exact hx
  · intro h hdom
    have hx := h hdom
    rw [← prefactor_mul_literalLeftSeries_eq_543_tsum,
      ← literalRightSeries_eq_543] at hx
    exact hx

/-! ## Bailey-boundary bridge -/

/-- The rigorous Chapter 6 reading inherited from Entry 5.4.3.  The left
side is the exact finite Bailey-boundary regularization already constructed
there; the target is expressed using the Chapter 6 printed right series. -/
noncomputable def boundaryRegularizedStatement (a q : ℂ) : Prop :=
  Filter.Tendsto
      (fun N : ℕ =>
        RNotes.PartII.Chapter05.Entry_5_4_3.normalizedFiniteLeft a q N)
      Filter.atTop
      (nhds ((1 / 2 : ℂ) * Entry_6_4_6.literalRightSeries a q))

/-- The exact finite Bailey producer, rewritten with the Entry 6.4.6 left
coefficient.  No denominator-admissibility hypothesis is needed: the Chapter
5 theorem derives the finite transform regularity from `‖q‖ < 1` and
`q ≠ 0`. -/
theorem finiteBoundaryIdentity_from_543
    (a q : ℂ) (N : ℕ)
    (hdom : Entry_6_4_6.printedDomain a q) (hq0 : q ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
        RNotes.PartII.Chapter05.Entry_5_4_3.betaBoundaryKernel q N k *
          ((1 + 1 / a) * Entry_6_4_6.literalLeftTerm a q k)) =
      RNotes.PartII.Chapter05.Entry_5_4_3.normalizedFiniteRight a q N := by
  calc
    (∑ k ∈ Finset.range (N + 1),
        RNotes.PartII.Chapter05.Entry_5_4_3.betaBoundaryKernel q N k *
          ((1 + 1 / a) * Entry_6_4_6.literalLeftTerm a q k)) =
      ∑ k ∈ Finset.range (N + 1),
        RNotes.PartII.Chapter05.Entry_5_4_3.betaBoundaryKernel q N k *
          RNotes.PartII.Chapter05.Entry_5_4_3.printedLeftTerm a q k := by
        apply Finset.sum_congr rfl
        intro k _hk
        rw [prefactor_mul_literalLeftTerm_eq_543]
    _ = RNotes.PartII.Chapter05.Entry_5_4_3.normalizedFiniteRight a q N :=
      RNotes.PartII.Chapter05.Entry_5_4_3.finiteBoundaryIdentity
        a q N hdom.2 hdom.1 hq0

/-- An auxiliary Bailey-boundary theorem for the Entry 6.4.6 coefficients,
inherited from the identical Entry 5.4.3 rows. This is not registered as the
source corrected theorem: that role belongs to the actual Abel evaluation.  The existing producer is punctured
at `q = 0`, so `hq0` is explicit rather than hidden in an invented
"denominator admissibility" predicate. -/
theorem entry_6_4_6
    (a q : ℂ) (hdom : Entry_6_4_6.printedDomain a q)
    (hq0 : q ≠ 0) :
    boundaryRegularizedStatement a q := by
  unfold boundaryRegularizedStatement
  rw [literalRightSeries_eq_543]
  exact RNotes.PartII.Chapter05.Entry_5_4_3.boundaryRegularized_identity
    a q hdom.2 hdom.1 hq0

end

end RNotes.PartII.Chapter06.Entry_6_4_6_Bridge


