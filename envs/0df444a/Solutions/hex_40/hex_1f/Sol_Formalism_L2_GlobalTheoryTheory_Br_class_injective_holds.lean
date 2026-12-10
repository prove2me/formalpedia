-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.class_injective_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T13:18:32.159751+00:00
-- url     : https://prove2.me/submissions/a3cae429-e7cb-4858-bf17-90bbb9fd23e2

import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_ae.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfSelfDual
import Definitions.hex_4c.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SymmetricClausesOfFormsNorm
import Theorems.hex_4a.hex_02.Thm_Formalism_L2_GlobalTheoryTheory_Br_class_injective_of_self_dual
import Theorems.hex_d6.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_Br_selfDualP_of_formsTiedSym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution : ClassMapInjective :=
  class_injective_of_self_dual (fun _ _ _ _ Tf => selfDualP_of_formsTiedSym Tf)
end Formalism.L2.GlobalTheoryTheory.Br
