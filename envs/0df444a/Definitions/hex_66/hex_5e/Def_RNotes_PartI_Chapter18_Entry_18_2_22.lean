-- Prove2me | Definitions.hex_66.hex_5e.Def_RNotes_PartI_Chapter18_Entry_18_2_22
-- name    : RNotes_PartI_Chapter18_Entry_18_2_22
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:41:41.752229+00:00
-- url     : https://prove2.me/theorems/665e9aae-4a95-584a-b04b-b7dad2dd1a36
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_22
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_22` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_22 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_d8.hex_23.Def_RNotes_PartI_Chapter03_CharacterLambertFive
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.22

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.22.
The statement is the proposition `RNotes.PartI.Chapter18.entry22` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_22

open RNotes RNotes.PartI.Chapter18

private theorem legendre5_eq_chi5 (n : ℕ) :
    RNotesQseries.Pending.Ch15RODE.legendre5 n = chi5 n := by
  have hm : n % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 5 <;>
    norm_num [RNotesQseries.Pending.Ch15RODE.legendre5, chi5, h]

/-- Entry 18.2.22: `entry22` holds for all parameters. -/
theorem entry_18_2_22 (q : ℂ) : RNotes.PartI.Chapter18.entry22 q := by
  unfold entry22
  intro hq
  change ‖q‖ < 1 at hq
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hn : fMinus (q ^ 5) ≠ 0 := by
    unfold fMinus
    exact eulerPochhammerInfinity_ne_zero (q ^ 5) hq5
  have h :=
    RNotes.PartI.Chapter03.CharacterLambertFive.character_lambert_five_weighted q hq
  apply (div_eq_iff hn).2
  simpa only [legendre5_eq_chi5, fMinus, RNotes.PartI.Chapter03.fm] using h.symm

end RNotes.PartI.Chapter18.Entry_18_2_22


