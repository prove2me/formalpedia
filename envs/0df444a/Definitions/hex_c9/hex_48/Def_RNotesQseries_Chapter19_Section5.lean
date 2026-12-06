-- Prove2me | Definitions.hex_c9.hex_48.Def_RNotesQseries_Chapter19_Section5
-- name    : RNotesQseries_Chapter19_Section5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:56:26.624682+00:00
-- url     : https://prove2.me/theorems/c948d759-41e7-5075-9bed-da9e38d5d6f7
-- title:
--   q-series library module Chapter19_Section5 (rnote support copy)
-- statement:
--   Support module `Chapter19_Section5` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 0 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter19_Section5 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 19 — k-sections of power series (foundation for MBI / general Ramanujan)

To prove `∀ n, 5 ∣ p(5n+4)` and the other Ramanujan congruence families
unconditionally, we need Hirschhorn-style algebra on (ZMod p)⟦X⟧ that
extracts the coefficients in a fixed residue class.  The natural tool is
the **k-section operator** at residue r:

  section_kr φ := mk (fun n => coeff φ (k·n + r))

This file defines that operator and proves its basic algebraic properties.
These are foundation lemmas for the MBI proof (Pending/Chapter16_MBI.lean)
and for discharging the formal-PS vanishing hypothesis needed by Chapter
19's `ramanujan_from_pochInf_vanishes`.

All theorems in this file are unconditional (no sorry, no axiom beyond
the core three).
-/

namespace RNotesQseries
namespace PartIV
namespace Ch19

open PowerSeries













end Ch19
end PartIV
end RNotesQseries


