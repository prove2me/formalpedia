-- Prove2me | Definitions.hex_75.hex_0e.Def_RNotes_Upstream_RogersRamanujanSecond
-- name    : RNotes_Upstream_RogersRamanujanSecond
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:05:49.675043+00:00
-- url     : https://prove2.me/theorems/750ee626-eadb-59e8-9c4f-996076bd6a63
-- title:
--   Lost Notebook formalization support module Upstream.RogersRamanujanSecond
-- statement:
--   Support module `RNotes.Upstream.RogersRamanujanSecond` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.RogersRamanujanSecond of the rnote repository at 70aab5fc.

import Definitions.hex_b3.hex_a3.Def_RNotesQseries_Chapter07_RRStep5H
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited second Rogers--Ramanujan facade

This module keeps the heavier `J(q,q)` Schur/Tannery development separate
from the first Rogers--Ramanujan facade so earlier import fingerprints remain
stable.
-/

namespace RNotes.Upstream

noncomputable abbrev rogersRamanujanSecondSeries (q : ℂ) : ℂ :=
  RNotesQseries.PartII.Ch07.rrJInf q q

/-- The upstream `J(q,q)` series is the second Rogers--Ramanujan sum. -/
theorem rogersRamanujanSecondSeries_eq_tsum (q : ℂ) :
    rogersRamanujanSecondSeries q =
      ∑' n : ℕ, q ^ (n ^ 2 + n) / finiteQPochhammer q n := by
  unfold rogersRamanujanSecondSeries
    RNotesQseries.PartII.Ch07.rrJInf
  apply tsum_congr
  intro n
  rw [RNotesQseries.PartII.Ch07.rrJTerm_eq]
  simp only [pow_two]
  rw [← pow_add]
  congr 2
  ring

/-- The second Rogers--Ramanujan identity in multiplicative form. -/
theorem rogersRamanujan_second
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rogersRamanujanSecondSeries q * modFiveProduct q 2 *
        modFiveProduct q 3 = 1 :=
  RNotesQseries.PartII.Ch07.rogersRamanujan_second q hq hq0

end RNotes.Upstream


