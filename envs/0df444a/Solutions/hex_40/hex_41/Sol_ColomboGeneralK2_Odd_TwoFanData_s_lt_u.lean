-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.s_lt_u
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:04.811041+00:00
-- url     : https://prove2.me/submissions/a97441b9-c268-4909-a5ce-8a7da318a415

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Theorems.hex_9b.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_lt_beta


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanData
theorem _root_.solution (j : Fin m) : D.s j < D.u j := by
  exact D.z_strict (D.alpha_lt_beta j)
end ColomboGeneralK2.Odd.TwoFanData
