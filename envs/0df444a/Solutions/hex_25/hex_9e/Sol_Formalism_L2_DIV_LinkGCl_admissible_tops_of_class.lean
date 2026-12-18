-- Prove2me | solution 1 for Formalism.L2.DIV.LinkGCl.admissible_tops_of_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:31.164618+00:00
-- url     : https://prove2.me/submissions/ed742e03-c935-45c3-88e5-6f9b7ab10264

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_AdmissibleClasses_LinkGCl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_da.hex_07.Thm_Formalism_MainNotions_Pk_admissible_tops_mertens
import Theorems.hex_47.hex_98.Thm_Formalism_MainNotions_Pk_topsF_of_chosenE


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
theorem _root_.solution {𝒜 : FamClass} {C0 : ℝ} (Fm : FamP eps) (hc : D3 C0 𝒜 Fm) : Formalism.MainNotions.G.Adm2F Fm :=
  admissible_tops_mertens Fm (topsF_of_chosenE Fm hc.2.1.choose_spec)
end Formalism.L2.DIV.LinkGCl
