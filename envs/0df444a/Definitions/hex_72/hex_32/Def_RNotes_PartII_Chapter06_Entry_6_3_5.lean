-- Prove2me | Definitions.hex_72.hex_32.Def_RNotes_PartII_Chapter06_Entry_6_3_5
-- name    : RNotes_PartII_Chapter06_Entry_6_3_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:08:58.038387+00:00
-- url     : https://prove2.me/theorems/723277f4-b0a0-5952-8363-8be6d1190edf
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_5
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_5 of the rnote repository at ff7e780a.

import Definitions.hex_58.hex_33.Def_RNotes_PartII_Chapter06_Entry_6_3_5_Auxiliary

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.3.5,
printed pages 119--120 and notebook page 5, states an identity for arbitrary
complex `a` on the open unit disk.

The final auxiliary quotient is not ordinary for all such parameters.  For
example, `q = 1/2` and `a = 2` make its first displayed denominator zero.
The primary theorem below absorbs that denominator into the source's outside
infinite product and uses the resulting shifted tail.  The printed quotient
is recovered on its exact finite-denominator regular locus.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_5

open RNotes
open scoped BigOperators

noncomputable section

def printedDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

def LiteralAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch
      (a * q) (Entry_6_3_5_Auxiliary.squaredBase q) n ≠ 0

noncomputable abbrev leftTerm := Entry_6_3_5_Auxiliary.leftTerm
noncomputable abbrev leftSeries := Entry_6_3_5_Auxiliary.leftSeries
noncomputable abbrev thetaTerm := Entry_6_3_5_Auxiliary.thetaTerm
noncomputable abbrev thetaSeries := Entry_6_3_5_Auxiliary.thetaSeries
noncomputable abbrev qOddProduct := Entry_6_3_5_Auxiliary.qOddProduct
noncomputable abbrev auxContinuedTerm :=
  Entry_6_3_5_Auxiliary.auxContinuedTerm
noncomputable abbrev auxContinuedSeries :=
  Entry_6_3_5_Auxiliary.auxContinuedSeries

noncomputable def aProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity
    (a * q) (Entry_6_3_5_Auxiliary.squaredBase q)

noncomputable def auxLiteralTerm (a q : ℂ) (n : ℕ) : ℂ :=
  thetaTerm a q n /
    Upstream.finiteQPoch
      (a * q) (Entry_6_3_5_Auxiliary.squaredBase q) (n + 1)

noncomputable def auxLiteralSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, auxLiteralTerm a q n

def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    2 * thetaSeries a q -
      qOddProduct q * aProduct a q * auxLiteralSeries a q

abbrev correctedStatement := Entry_6_3_5_Auxiliary.correctedStatement

/-- The product-tail continuation holds for every complex `a` throughout
the chapter disk. -/
theorem correctedIdentity (a q : ℂ) (h : printedDomain a q) :
    correctedStatement a q :=
  Entry_6_3_5_Auxiliary.correctedIdentity a q h

/-! ## Bridge to the printed quotient -/

theorem aProduct_mul_auxLiteralSeries
    (a q : ℂ) (h : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    aProduct a q * auxLiteralSeries a q = auxContinuedSeries a q := by
  have hQ := Entry_6_3_5_Auxiliary.squaredBase_norm_lt_one q h
  unfold aProduct auxLiteralSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) (Entry_6_3_5_Auxiliary.squaredBase q) hQ (n + 1)
  rw [hsplit]
  unfold auxLiteralTerm Entry_6_3_5_Auxiliary.auxContinuedTerm
  simp only [div_eq_mul_inv]
  have hcancel := mul_inv_cancel₀ (hreg (n + 1))
  calc
    (Upstream.finiteQPoch (a * q)
          (Entry_6_3_5_Auxiliary.squaredBase q) (n + 1) *
        qPochhammerInfinity
          ((a * q) * Entry_6_3_5_Auxiliary.squaredBase q ^ (n + 1))
          (Entry_6_3_5_Auxiliary.squaredBase q)) *
        (thetaTerm a q n *
          (Upstream.finiteQPoch (a * q)
            (Entry_6_3_5_Auxiliary.squaredBase q) (n + 1))⁻¹) =
      (Upstream.finiteQPoch (a * q)
          (Entry_6_3_5_Auxiliary.squaredBase q) (n + 1) *
        (Upstream.finiteQPoch (a * q)
          (Entry_6_3_5_Auxiliary.squaredBase q) (n + 1))⁻¹) *
        (thetaTerm a q n *
          qPochhammerInfinity
            ((a * q) * Entry_6_3_5_Auxiliary.squaredBase q ^ (n + 1))
            (Entry_6_3_5_Auxiliary.squaredBase q)) := by ring
    _ = _ := by rw [hcancel]; ring

theorem aProduct_ne_zero
    (a q : ℂ) (h : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    aProduct a q ≠ 0 := by
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch
    (a * q) (Entry_6_3_5_Auxiliary.squaredBase q)
      (Entry_6_3_5_Auxiliary.squaredBase_norm_lt_one q h) hreg

/-- On the exact regular locus, the corrected theorem is the ordinary
quotient identity printed by Andrews and Berndt. -/
theorem regularLocusIdentity (a q : ℂ) (h : printedDomain a q)
    (hreg : LiteralAdmissible a q) : literalStatement a q := by
  have hcorrected := correctedIdentity a q h
  have hbridge := aProduct_mul_auxLiteralSeries a q h hreg
  unfold Entry_6_3_5_Auxiliary.correctedStatement at hcorrected
  rw [literalStatement]
  calc
    leftSeries a q =
        2 * thetaSeries a q - qOddProduct q * auxContinuedSeries a q :=
      hcorrected
    _ = 2 * thetaSeries a q -
        qOddProduct q * aProduct a q * auxLiteralSeries a q := by
      rw [← hbridge]
      ring

/-- The relation theorem records both facts needed to read the source in its
ordinary analytic sense: the target left denominator is always regular, and
the sole auxiliary quotient is absorbed by its outside product. -/
theorem relationToSource (a q : ℂ) (h : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    (∀ n : ℕ, Upstream.finiteQPoch (-q) q n ≠ 0) ∧
      aProduct a q * auxLiteralSeries a q = auxContinuedSeries a q := by
  constructor
  · intro n
    exact finiteQPoch_ne_zero_of_norm_lt_one
      (-q) q (by first | exact h | (have hsimpa_aux := h; simp [printedDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [printedDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta printedDomain; simpa [printedDomain] using h) | simpa [printedDomain] using h ) h n
  · exact aProduct_mul_auxLiteralSeries a q h hreg

/-! ## Failure of the printed parameter domain -/

/-- At the first omitted pole the displayed auxiliary summand already has a
zero denominator at source index `n = 0` (prefix length one). -/
theorem printedDomain_allows_auxiliary_pole :
    printedDomain 2 (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 2 (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, Complex.norm_real]
  · intro hreg
    have hbad := hreg 1
    norm_num [LiteralAdmissible, Entry_6_3_5_Auxiliary.squaredBase,
      Upstream.finiteQPoch] at hbad

end

end RNotes.PartII.Chapter06.Entry_6_3_5


