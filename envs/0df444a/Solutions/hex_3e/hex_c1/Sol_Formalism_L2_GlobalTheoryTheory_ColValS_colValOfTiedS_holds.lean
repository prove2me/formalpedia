-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:02:11.484479+00:00
-- url     : https://prove2.me/submissions/77b37468-ad41-4141-aedd-d0c98aae196d

import Definitions.hex_a9.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_NatInvMemIntW
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_17.hex_fa.Def_Formalism_LocalToGlobal_GlobalTheory_TransposeBaseMatrixInfinity
import Theorems.hex_ba.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_finCo_of
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_ff.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_fin
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word} (B : ColBase D u)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution : Formalism.MainNotions.RT.ColumnValuationFromTwistCompatibility :=
  colValOfTiedS_of_fin fun _ F _ u B hB => finCo_of (fun u => (F.forms u).to0) u B hB
end Formalism.L2.GlobalTheoryTheory.ColValS
