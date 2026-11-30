-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restBracket_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:18:13.883165+00:00
-- url     : https://prove2.me/submissions/01afdf5b-f291-4d6c-b53c-9b1215c48879

import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Definitions.hex_a9.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeBeyond
import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Theorems.hex_53.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_bracket_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono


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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hF : RestPairFacts) (hN : CoarseDegreesLargeBeyond) : RestBracket :=
  TransportedAlt.mono (fun _ _ _ _ _ _ _ _ _ _ h => bracket_of h.1 h.2) (hF.and hN)
end Formalism.MainNotions.ColumnSystems.Pf
