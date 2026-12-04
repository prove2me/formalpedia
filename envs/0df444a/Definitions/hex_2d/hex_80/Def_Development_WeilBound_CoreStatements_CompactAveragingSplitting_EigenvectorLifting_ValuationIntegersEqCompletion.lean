-- Prove2me | Definitions.hex_2d.hex_80.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ValuationIntegersEqCompletion
-- name    : Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ValuationIntegersEqCompletion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:17:43.355982+00:00
-- url     : https://prove2.me/theorems/2d808a40-1894-5e62-a203-c31a4b283686
-- title:
--   Valuation Integers Eq Completion
-- statement:
--   Definitions and structural lemmas for Valuation Integers Eq Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ValuationIntegersEqCompletion.lean

import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end PositivityTheory.ThK.SplitAsm


