-- Prove2me | Definitions.hex_94.hex_f6.Def_RNotesQseries_Chapter17_SectionBridge
-- name    : RNotesQseries_Chapter17_SectionBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:57:41.750527+00:00
-- url     : https://prove2.me/theorems/94f6fe88-d677-5bf7-87e9-3b6bef2eca57
-- title:
--   q-series library module Chapter17_SectionBridge (rnote support copy)
-- statement:
--   Support module `Chapter17_SectionBridge` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 0 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter17_SectionBridge of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_c9.hex_48.Def_RNotesQseries_Chapter19_Section5
import Definitions.hex_67.hex_da.Def_RNotesQseries_Chapter01_GenFun

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Section-operator bridge to general ∀n Ramanujan congruence

This file gives the precise iff-translation between the k-section of
`partitionGenFun (ZMod p)` vanishing and the general `∀ n, p ∣ p(p·n+r)`
Ramanujan congruence statement.

Combined with Pending/Chapter16_MBI.lean (whose formal-PS form, once
proved, directly gives the section vanishing for (p, r) = (5, 4)), this
provides the missing link from MBI to the general Ramanujan ∀n theorem.
-/

namespace RNotesQseries
namespace PartIV
namespace Ch17

open PowerSeries
open RNotesQseries.PartIV.Ch19





end Ch17
end PartIV
end RNotesQseries


