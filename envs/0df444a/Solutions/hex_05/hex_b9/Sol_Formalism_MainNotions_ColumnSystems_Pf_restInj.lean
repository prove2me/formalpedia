-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:52:01.212259+00:00
-- url     : https://prove2.me/submissions/deba329b-8e0e-437a-b72e-cea8e9183a4a

import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
import Theorems.hex_42.hex_f7.Thm_Formalism_MainNotions_ColumnSystems_Pf_ltot_inj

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
theorem _root_.solution : RestInj := fun _ _ _ _ _ _ _ D => ltot_inj D
end Formalism.MainNotions.ColumnSystems.Pf
