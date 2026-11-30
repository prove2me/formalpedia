-- Prove2me | solution 1 for P2M_Formalism_MainNotions_flipOneThree_Pf_lpRingIndep_of___2609ebc91417
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:23.589618+00:00
-- url     : https://prove2.me/submissions/88accb58-b1f7-4c4e-b85b-c24f51537298

import Definitions.hex_7d.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_HLepolyTr
import Definitions.hex_3e.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LpRingIndepOf
import Theorems.hex_c2.hex_21.Thm_Formalism_MainNotions_flipOneThree_Pf_restRSIso_of
import Theorems.hex_d9.hex_46.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_lpRingIndep_of__5f402e6837b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hW : WittIdent) (hO : RestOIso) : LPRingIndep := lpRingIndep_of' (restRSIso_of hW hO)
end Formalism.MainNotions.flipOneThree.Pf
