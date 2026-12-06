-- Prove2me | Definitions.hex_2e.hex_3d.Def_RNotesQseries_Pending_RR_AnalyticProof_H
-- name    : RNotesQseries_Pending_RR_AnalyticProof_H
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:32:36.353595+00:00
-- url     : https://prove2.me/theorems/2e3d542a-f6a7-5307-9415-50c77db8854c
-- title:
--   q-series library module Pending.RR_AnalyticProof_H (rnote support copy)
-- statement:
--   Support module `Pending.RR_AnalyticProof_H` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 0 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.RR_AnalyticProof_H of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_b3.hex_a3.Def_RNotesQseries_Chapter07_RRStep5H
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rogers-Ramanujan analytic identity over `ℂ`, H side

This file packages the Complex-valued second Rogers-Ramanujan identity

`rrJInf q q * (q;q)_∞ = pentagonal014(q)`

for `‖q‖ < 1`.
-/

namespace RNotesQseries
namespace Pending
namespace RRAnalyticProofH

open Filter Topology
open RNotesQseries.PartII.Ch07
open RNotesQseries.Pending.JTPFormalPSPentagonal









end RRAnalyticProofH
end Pending
end RNotesQseries


