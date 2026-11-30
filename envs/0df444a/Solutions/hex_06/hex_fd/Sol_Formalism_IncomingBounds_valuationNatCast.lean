-- Prove2me | solution 1 for Formalism.IncomingBounds.valuationNatCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:53:41.008492+00:00
-- url     : https://prove2.me/submissions/79ffb3a9-7544-496e-a6a7-7cf59e73682b

import Definitions.hex_fe.hex_44.Def_Formalism_IncomingBounds_DefsThmP
import Definitions.hex_4a.hex_ad.Def_Formalism_IncomingBounds_FlowDegreeBounds_ProdRangeEqFactorialMulProdIco
import Definitions.hex_78.hex_70.Def_Formalism_IncomingBounds_FlowDegreeBounds_ThmPExp
import Theorems.hex_e8.hex_bf.Thm_Formalism_IncomingBounds_thmPExp_valNat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Finset
open Formalism Formalism.IncomingBounds
namespace Formalism.IncomingBounds
theorem _root_.solution : ValNat := thmPExp_valNat
end Formalism.IncomingBounds
