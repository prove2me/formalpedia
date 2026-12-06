-- Prove2me | Definitions.hex_4a.hex_55.Def_RNotes_PartIII_Basic
-- name    : RNotes_PartIII_Basic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:58:13.118792+00:00
-- url     : https://prove2.me/theorems/4a55488d-60e6-5707-aa25-ca9e57fff6fa
-- title:
--   Lost Notebook formalization support module PartIII.Basic
-- statement:
--   Support module `RNotes.PartIII.Basic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Basic of the rnote repository at 10f18208.

import Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries
import Definitions.hex_ad.hex_71.Def_RNotes_PartIII_Basic_Partition

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Basic

open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Basic.Partition

/-- Re-export qPochhammerInf as qPochhammerInfinite for compatibility. -/
noncomputable abbrev qPochhammerInfinite (a q : ℂ) : ℂ := qPochhammerInf a q

/-- Re-export partition as partitionFunction for compatibility. -/
abbrev partitionFunction (n : ℕ) : ℕ := partition n

end RNotes.PartIII.Basic


