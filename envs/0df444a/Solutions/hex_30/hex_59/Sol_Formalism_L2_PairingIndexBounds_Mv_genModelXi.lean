-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.genModelXi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:05.126952+00:00
-- url     : https://prove2.me/submissions/36795cc7-f30a-4b95-a17e-df9fbb530215

import Definitions.hex_6a.hex_f6.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_FourierTransformIdentityHolds
import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
import Definitions.hex_6b.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_LinearExtensionHolds
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_RelIndexLeOfPairing
import Definitions.hex_8e.hex_9a.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_MovesComposeU
import Theorems.hex_9a.hex_94.Thm_Formalism_L2_PairingIndexBounds_Mv_xiExists
import Theorems.hex_57.hex_f1.Thm_Formalism_L2_PairingIndexBounds_Mv_extendLin
import Theorems.hex_56.hex_75.Thm_Formalism_L2_PairingIndexBounds_Mv_movesU
import Theorems.hex_80.hex_e3.Thm_Formalism_L2_PairingIndexBounds_Mv_GenModelXi_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution : GenModelXi := GenModelXi_of xiExists movesU extendLin
end Formalism.L2.PairingIndexBounds.Mv
