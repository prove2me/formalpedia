-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.weylEqDualNabla_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:24.504865+00:00
-- url     : https://prove2.me/submissions/edee90a3-f6e8-4977-908f-11f47e615161

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_0d.hex_6e.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_WeTransposeWordTransposeWord
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Theorems.hex_a4.hex_9c.Thm_Formalism_L2_DIV_weyl_eq_dual_nabla_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution : Formalism.GradedWeylDivisibility.WeylEqDualNabla := Formalism.L2.DIV.weyl_eq_dual_nabla_holds
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
