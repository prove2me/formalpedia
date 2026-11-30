-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_blocks_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:36:30.365246+00:00
-- url     : https://prove2.me/submissions/ce195330-3ea7-4840-b08c-f8eea008b41e

import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_7b.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksHolds
import Theorems.hex_2e.hex_87.Thm_Formalism_MainNotions_ColumnSystems_Pf_restPairS
import Theorems.hex_9e.hex_12.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_blocks_of_S_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : KeptBlocksBeyondThreshold := kept_blocks_of_S_line restPairS
end Formalism.MainNotions.ColumnSystems.Pf
