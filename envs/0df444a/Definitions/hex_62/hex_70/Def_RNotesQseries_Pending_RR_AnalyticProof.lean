-- Prove2me | Definitions.hex_62.hex_70.Def_RNotesQseries_Pending_RR_AnalyticProof
-- name    : RNotesQseries_Pending_RR_AnalyticProof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:32:13.470695+00:00
-- url     : https://prove2.me/theorems/62702f8c-212c-5b36-968f-47988715f9f3
-- title:
--   q-series library module Pending.RR_AnalyticProof (rnote support copy)
-- statement:
--   Support module `Pending.RR_AnalyticProof` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 0 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.RR_AnalyticProof of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_c5.hex_dd.Def_RNotesQseries_Chapter07_RRStep5
import Definitions.hex_23.hex_fd.Def_RNotesQseries_Chapter09_BaileyLemma
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rogers-Ramanujan analytic identity over `ℂ`

This file packages the Complex-valued target

`rrJInf 1 q * (q;q)_∞ = pentagonal023(q)`

for `‖q‖ < 1`.

It also exposes the Bailey-lemma interface at `x = 1`: once the JTP-derived
pair is available as an `IsBaileyPairByM`, `theorem92` applies over `ℂ` with
the nonzero denominator hypotheses discharged from `‖q‖ < 1`.
-/

namespace RNotesQseries
namespace Pending
namespace RRAnalyticProof

open Filter Topology
open RNotesQseries.PartII.Ch07
open RNotesQseries.PartII.Ch09
open RNotesQseries.Pending.JTPFormalPSPentagonal





















end RRAnalyticProof
end Pending
end RNotesQseries


