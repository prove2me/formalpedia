-- Prove2me | solution 1 for P2M_PI_SzEatI_W_w___nonneg_efe6af59b9df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:39.492133+00:00
-- url     : https://prove2.me/submissions/4a1358d6-b45b-40a7-a9bc-07d7760a47e0

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Theorems.hex_3f.hex_a3.Thm_PI_SzEatI_W_x_pos
import Theorems.hex_d5.hex_ac.Thm_P2M_PI_SzEatI_W_b__pos_fa57f353c755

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
theorem _root_.solution : 0 ≤ L.sc.w'' D.R.n :=
  div_nonneg (b'_pos L).le (mul_nonneg (x_pos L).le (Nat.cast_nonneg _))
end PI.SzEatI.W
