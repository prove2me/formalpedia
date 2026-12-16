-- Prove2me | Definitions.hex_c3.hex_e5.Def_RNotes_PartII_Chapter04_Entry_4_3_4
-- name    : RNotes_PartII_Chapter04_Entry_4_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:19:23.702504+00:00
-- url     : https://prove2.me/theorems/c3e59272-9e27-5f4d-b00f-77a3e8d7f299
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_4
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_4 of the rnote repository at ff7e780a.

import Definitions.hex_b3.hex_13.Def_RNotes_PartII_Chapter04_Entry_4_3_4_Analytic
import Definitions.hex_00.hex_92.Def_RNotes_PartII_Chapter04_Entry_4_3_4_Telescope

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RNotes.PartII.Chapter04.Entry_4_3_4

open RNotes

/-! The direct telescope proves a source-neutral normalized identity.  The
following equivalence records the exact change of variables and the single
nonzero head factor used to recover the printed odd denominator. -/

def normalizedStatement (y q : ℂ) : Prop :=
  telescopeSeries y q = (1 + y) * falseThetaSeries y q

theorem relationToSource (a q : ℂ) (h : sourceDomain a q) :
    normalizedStatement (a * q) q ↔ statement a q := by
  unfold normalizedStatement statement
  rw [telescopeSeries_eq_one_add_mul_leftSeries434 a q h,
    falseThetaSeries_eq_rightSeries434 a q]
  have hfactor : 1 + a * q ≠ 0 := one_add_aq_ne_zero a q h
  constructor
  · intro hnormalized
    exact mul_left_cancel₀ hfactor hnormalized
  · intro hsource
    rw [hsource]

/-! Entry 4.3.4 is registered on the full source domain: the chapter disk
and the additional bound printed on the Entry line. -/

theorem identity
    (a q : ℂ) (h : sourceDomain a q) :
    statement a q :=
  (relationToSource a q h).mp (by
    exact telescopeIdentity (a * q) q h.2 h.1)

/-! Endpoint regressions: the source disk includes both `q = 0` and `a = 0`.
These wrappers make accidental punctured-domain assumptions visible without
changing the registered source statement. -/

theorem identity_q_zero (a : ℂ) : statement a 0 := by
  exact identity a 0 ⟨by norm_num, by simp⟩

theorem identity_a_zero (q : ℂ) (hq : ‖q‖ < 1) : statement 0 q := by
  exact identity 0 q ⟨hq, by simp⟩

end RNotes.PartII.Chapter04.Entry_4_3_4


