-- Prove2me | solution 1 for PI.SzEatI.W.a_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:58.480873+00:00
-- url     : https://prove2.me/submissions/c5300448-30b3-4129-8e68-5bc71c750ebf

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Theorems.hex_3f.hex_a3.Thm_PI_SzEatI_W_x_pos
import Theorems.hex_7a.hex_55.Thm_PI_SzEatI_W_b_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)
namespace PI.SzEatI.W
theorem _root_.solution : 0 < L.sc.a := mul_pos (x_pos L) (b_pos L)
end PI.SzEatI.W
