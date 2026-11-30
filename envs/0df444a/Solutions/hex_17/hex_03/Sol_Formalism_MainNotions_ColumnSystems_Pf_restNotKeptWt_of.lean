-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restNotKeptWt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:01:58.02451+00:00
-- url     : https://prove2.me/submissions/4de6f9ee-7c9b-4fcf-b0d2-bad68fa6c037

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Theorems.hex_22.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_notKeptWt_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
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
theorem _root_.solution (hW : WtBoundAt) (hB : RestBracket) : RestNotKeptWt :=
  TransportedAlt.mono (fun _ _ _ _ _ _ _ _ _ _ h => notKeptWt_of hW h) hB
end Formalism.MainNotions.ColumnSystems.Pf
