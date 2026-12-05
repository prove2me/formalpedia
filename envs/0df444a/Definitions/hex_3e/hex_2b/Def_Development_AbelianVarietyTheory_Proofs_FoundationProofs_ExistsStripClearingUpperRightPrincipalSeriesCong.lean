-- Prove2me | Definitions.hex_3e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsStripClearingUpperRightPrincipalSeriesCong
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsStripClearingUpperRightPrincipalSeriesCong
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:50:48.971729+00:00
-- url     : https://prove2.me/theorems/3e2b03a8-131f-5655-af15-1802c57dc0a8
-- title:
--   Exists Strip Clearing Upper Right Principal Series Cong
-- statement:
--   Definitions and structural lemmas for Exists Strip Clearing Upper Right Principal Series Cong, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsStripClearingUpperRightPrincipalSeriesCong.lean

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_12.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetBlocks
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMemStatement
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupMulClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
namespace GlobalTheory.PsType.ClearBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.PsType.ClearBlock
namespace GlobalTheory.PsType
end GlobalTheory.PsType


