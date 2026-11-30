-- Prove2me | solution 1 for P2M_PI_SzEatI_W_w___le_b__96b7a606f600
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:33.677151+00:00
-- url     : https://prove2.me/submissions/7025e22d-96b8-460a-87b0-278f90ed0fbf

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Theorems.hex_5b.hex_e6.Thm_PI_SzEatI_W_x_one_le
import Theorems.hex_d5.hex_ac.Thm_P2M_PI_SzEatI_W_b__pos_fa57f353c755
import Theorems.hex_50.hex_c2.Thm_PI_SzEatI_W_n_one_le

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
theorem _root_.solution : L.sc.w'' D.R.n ≤ L.sc.b' :=
  div_le_self (b'_pos L).le (one_le_mul_of_one_le_of_one_le (x_one_le L) (n_one_le (D := D)))
end PI.SzEatI.W
