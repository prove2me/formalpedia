-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_blocks_of_kept_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:42.42235+00:00
-- url     : https://prove2.me/submissions/c2115641-3a4e-4cfa-a456-c47c8b323be8

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_a4.hex_d9.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_levels_hold
import Theorems.hex_0f.hex_a1.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_blocks_of_parts
import Theorems.hex_09.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_thresholds_hold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h1 : KeptPairsBeyond) : KeptBlocksBeyondThreshold := kept_blocks_of_parts h1 kept_levels_hold kept_thresholds_hold
end Formalism.MainNotions.ColumnSystems.Pf
