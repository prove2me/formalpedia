-- Prove2me | solution 1 for GlobalTheory.T.unramified_class_of_cm_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:14:05.848184+00:00
-- url     : https://prove2.me/submissions/dfb4c16c-c5f0-4fc3-9d34-c7dc6d483286

import Mathlib
import Definitions.hex_86.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedClassOfCmHost
import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_ce.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedClassOfCmHostStatement
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_d6.hex_3b.Thm_GlobalTheory_MassLink_host_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, letI : IsCMField D.host.E := D.host.isCMField_hostE; GlobalTheory.UCls.Unr D.host.E := by
  first | exact @GlobalTheory.MassLink.host_unr | exact GlobalTheory.MassLink.host_unr | (intros; apply GlobalTheory.MassLink.host_unr <;> assumption)
end _root_.GlobalTheory.T
