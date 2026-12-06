-- Prove2me | Definitions.hex_a2.hex_48.Def_RNotesQseries_Chapter17_PerTermAnalysis
-- name    : RNotesQseries_Chapter17_PerTermAnalysis
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:56:56.211915+00:00
-- url     : https://prove2.me/theorems/a248fff1-f167-5a4a-a03a-4a3d56984e76
-- title:
--   q-series library module Chapter17_PerTermAnalysis (rnote support copy)
-- statement:
--   Support module `Chapter17_PerTermAnalysis` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 0 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter17_PerTermAnalysis of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_8d.hex_45.Def_RNotesQseries_Chapter17_Mod5ResidueAnalysis
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Per-term mod-5 residue obstruction (helpers)

Helpers for closing the Finset.sum convolution sorry in
`Pending/Chapter17_Ramanujan5Conditional.lean`.

Strategy: when `jacobiTripleSign n ≠ 0`, the `List.find?` in its
definition returned `some k`, giving us `k ≤ n` with `n = k(k+1)/2`.
Similarly for `pentagonalSign`.

These extraction lemmas are the bridge from the existential structure
of `jacobiTripleSign` / `pentagonalSign` (defined via `find?`) to
explicit triangular / pentagonal indices, which the residue analysis
of `Chapter17_Mod5ResidueAnalysis` can then dispatch.
-/

namespace RNotesQseries
namespace PartIV
namespace Ch17

open RNotesQseries.PartIV.Ch19
open RNotesQseries.PartI.Ch04Franklin





/-! ## Cast-to-ZMod-5 helpers for triangular and pentagonal residues -/















end Ch17
end PartIV
end RNotesQseries


