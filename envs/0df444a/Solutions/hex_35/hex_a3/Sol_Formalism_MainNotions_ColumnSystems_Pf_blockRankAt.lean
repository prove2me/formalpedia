-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.blockRankAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:54:02.193131+00:00
-- url     : https://prove2.me/submissions/d20be775-78b4-499d-a10e-f2f069b3cd87

import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
import Theorems.hex_05.hex_b9.Thm_Formalism_MainNotions_ColumnSystems_Pf_restInj
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_ColumnSystems_Pf_blockRankAt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : BlockRankAt := blockRankAt_of restInj
end Formalism.MainNotions.ColumnSystems.Pf
