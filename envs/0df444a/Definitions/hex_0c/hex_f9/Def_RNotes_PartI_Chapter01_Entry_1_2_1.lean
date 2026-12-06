-- Prove2me | Definitions.hex_0c.hex_f9.Def_RNotes_PartI_Chapter01_Entry_1_2_1
-- name    : RNotes_PartI_Chapter01_Entry_1_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:00:32.417187+00:00
-- url     : https://prove2.me/theorems/0cf9aad3-0ee6-51ea-88a6-f867eba300c3
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Entry_1_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter01.Entry_1_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Entry_1_2_1 of the rnote repository at 70aab5fc.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 1.2.1: statement interfaces

The definitions freeze the literal, denominator-cleared, and regular-locus
targets before proof implementation.  The final lemmas certify the defect in
the printed domain at `x = 1`; they do not register the identity itself as
completed.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_1

open RNotes

noncomputable def lhs (lambda x : ℂ) : ℂ :=
  ramanujanTheta (-(lambda ^ 2 * x ^ 3)) (-(lambda * x ^ 6)) +
    x * ramanujanTheta (-lambda) (-(lambda ^ 2 * x ^ 9))

noncomputable def numerator (lambda x : ℂ) : ℂ :=
  ramanujanTheta (-(x ^ 2)) (-(lambda * x)) *
    eulerFunction (lambda * x ^ 3)

noncomputable def denominator (lambda x : ℂ) : ℂ :=
  ramanujanTheta (-x) (-(lambda * x ^ 2))

def sourceDomain (lambda x : ℂ) : Prop :=
  ‖lambda * x ^ 3‖ < 1

noncomputable def crossMultipliedStatement (lambda x : ℂ) : Prop :=
  lhs lambda x * denominator lambda x = numerator lambda x

noncomputable def regularLocusStatement (lambda x : ℂ) : Prop :=
  denominator lambda x ≠ 0 ∧
    lhs lambda x = numerator lambda x / denominator lambda x

/-- At `x = 1`, the printed condition reduces to `‖lambda‖ < 1`. -/
theorem sourceDomain_at_one (lambda : ℂ) (hlambda : ‖lambda‖ < 1) :
    sourceDomain lambda 1 := by
  simpa [sourceDomain] using hlambda

/--
The displayed denominator vanishes at `x = 1`, throughout the open unit disk
in the `lambda` parameter.
-/
theorem denominator_at_one (lambda : ℂ) (hlambda : ‖lambda‖ < 1) :
    denominator lambda 1 = 0 := by
  have hneg : ‖-lambda‖ < 1 := by simpa using hlambda
  simpa [denominator] using RNotes.ramanujanTheta_neg_one (-lambda) hneg

/-- The printed source domain does not imply membership in the regular locus. -/
theorem not_regularLocus_at_one (lambda : ℂ) (hlambda : ‖lambda‖ < 1) :
    ¬regularLocusStatement lambda 1 := by
  intro hregular
  exact hregular.1 (denominator_at_one lambda hlambda)

/-- A concrete certificate that the printed domain permits a zero denominator. -/
theorem sourceDomain_allows_zero_denominator :
    ∃ lambda x : ℂ, sourceDomain lambda x ∧ denominator lambda x = 0 := by
  refine ⟨0, 1, ?_, ?_⟩
  · norm_num [sourceDomain]
  · exact denominator_at_one 0 (by norm_num)

end RNotes.PartI.Chapter01.Entry_1_2_1


