-- Prove2me | solution 1 for Formalism.L2.DIV.LinkGCl.gTiedF_of_sel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:10:28.779573+00:00
-- url     : https://prove2.me/submissions/30f2ffdf-9260-4e85-84b4-de5ffc26c0f0

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_AdmissibleClasses_LinkGCl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_4a.Thm_Formalism_L2_Top3_tied_families_of_choice
import Theorems.hex_95.hex_62.Thm_Formalism_L2_gTiedF_of_C2S


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LinkGCl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.L2.Top3
variable {eps : ℝ}
namespace Formalism.L2.DIV.LinkGCl
theorem _root_.solution (Fm : FamP eps) (s : Formalism.L2.TSelF Fm) : Formalism.L2.G.GroupCompatibilityFamily Fm :=
  Formalism.L2.gTiedF_of_C2S Fm (tied_families_of_choice s)
end Formalism.L2.DIV.LinkGCl
