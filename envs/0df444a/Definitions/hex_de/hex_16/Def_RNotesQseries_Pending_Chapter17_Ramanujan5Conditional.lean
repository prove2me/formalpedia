-- Prove2me | Definitions.hex_de.hex_16.Def_RNotesQseries_Pending_Chapter17_Ramanujan5Conditional
-- name    : RNotesQseries_Pending_Chapter17_Ramanujan5Conditional
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:58:43.457332+00:00
-- url     : https://prove2.me/theorems/de16eff4-e8ba-5b23-8334-889e15dd3f8e
-- title:
--   q-series library module Pending.Chapter17_Ramanujan5Conditional (rnote support copy)
-- statement:
--   Support module `Pending.Chapter17_Ramanujan5Conditional` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 0 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter17_Ramanujan5Conditional of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_c9.hex_48.Def_RNotesQseries_Chapter19_Section5
import Definitions.hex_94.hex_f6.Def_RNotesQseries_Chapter17_SectionBridge
import Definitions.hex_8d.hex_45.Def_RNotesQseries_Chapter17_Mod5ResidueAnalysis
import Definitions.hex_a2.hex_48.Def_RNotesQseries_Chapter17_PerTermAnalysis
import Definitions.hex_f0.hex_63.Def_RNotesQseries_Pending_JacobiCubeAnalyticToFormal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Ramanujan's `5 ∣ p(5n+4)` conditional on B2 (Jacobi triple product formal-PS)

This file assembles the full unconditional proof of Ramanujan's first
congruence `∀ n, 5 ∣ p(5n+4)`, **conditional on the single deep open
theorem B2**:

  `(qPochInfPS R)^3 = jacobiThetaPS R`        (formal power series version)

Once B2 is closed (which requires Sylvester's combinatorial bijection
or an analytic ↔ formal Taylor uniqueness bridge), the unconditional
Ramanujan congruence drops out as a corollary of:

  - `Chapter17_SectionBridge.ramanujan_congruence_from_section_vanishing`
  - `Chapter17_Mod5ResidueAnalysis.triangular_plus_pentagonal_ne_four`
  - `Chapter19.ramanujan_key_identity`
  - `Chapter19_Section5.section_kr_X_pow_mul_expand` / `_expand_eq_zero`

This conditional theorem is currently the cleanest summary of the
session's real-proof investment.  No `sorry` — only `B2` as an explicit
quantified hypothesis.
-/

namespace RNotesQseries
namespace PartIV
namespace Ch17

open RNotesQseries.PartIV.Ch19





















end Ch17
end PartIV
end RNotesQseries


