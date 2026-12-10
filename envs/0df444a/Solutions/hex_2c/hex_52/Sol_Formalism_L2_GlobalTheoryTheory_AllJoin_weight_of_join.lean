-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.AllJoin.weight_of_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:49:10.639486+00:00
-- url     : https://prove2.me/submissions/cb3ab35d-5e09-4921-a53a-c5c41bb40072

import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_ed.hex_6b.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoinP
import Theorems.hex_26.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_AllJoin_tieVecW_of_join
import Theorems.hex_7d.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_weightAllRows_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.AllJoin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN Formalism.L2.GlobalTheoryTheory.ConcNWeight
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.AllJoin
theorem _root_.solution {A : AllRows D} (hL : admLq D) (hA : TieAdmG D) (hR : RangeW D) (hJ : AllJoinA A) :
    WeightAllRows A :=
  weightAllRows_of A hL hA hR (tieVecW_of_join hJ)
end Formalism.L2.GlobalTheoryTheory.AllJoin
