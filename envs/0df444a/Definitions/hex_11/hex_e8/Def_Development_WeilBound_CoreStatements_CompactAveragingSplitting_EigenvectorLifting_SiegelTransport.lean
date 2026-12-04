-- Prove2me | Definitions.hex_11.hex_e8.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransport
-- name    : Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransport
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:41:22.866605+00:00
-- url     : https://prove2.me/theorems/11e86824-7fc1-5c8b-8d29-19a3c196459a
-- title:
--   Siegel Transport
-- statement:
--   Definitions and structural lemmas for Siegel Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SiegelTransport.lean

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_62.hex_b9.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransportAlg
import Definitions.hex_6d.hex_4e.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransportAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThK
open Matrix GlobalTheory.WeilM SiegelT
end PositivityTheory.ThK


