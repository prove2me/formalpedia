-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restTSOp_of_opF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:00:16.857096+00:00
-- url     : https://prove2.me/submissions/07e283b5-4ec6-410a-9340-809f94ff821c

import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
import Definitions.hex_8c.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FormCoreSKXOf
import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
import Theorems.hex_96.hex_28.Thm_Formalism_MainNotions_TestSideCounting_restTSX
import Theorems.hex_b9.hex_b0.Thm_Formalism_MainNotions_TestSideCounting_restTSOp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hOp : RestOpF) (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestTSOp D CLa Ck Crk Cdeg :=
  restTSOp_of restTSX hOp D CLa Ck Crk Cdeg
end Formalism.MainNotions.TestSideCounting
