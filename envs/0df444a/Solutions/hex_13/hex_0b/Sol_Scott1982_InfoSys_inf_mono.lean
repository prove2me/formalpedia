-- Prove2me | solution 1 for Scott1982.InfoSys.inf_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:35.813385+00:00
-- url     : https://prove2.me/submissions/071852f5-68f0-4604-bff3-44ca69e35f4f

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Theorems.hex_9e.hex_7e.Thm_Scott1982_InfoSys_inf_le_left
import Theorems.hex_c0.hex_c7.Thm_Scott1982_InfoSys_inf_le_right
import Theorems.hex_20.hex_c8.Thm_Scott1982_InfoSys_le_inf

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {x₁ x₂ y₁ y₂ : sys.Element} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    sys.inf x₁ y₁ ≤ sys.inf x₂ y₂ :=
  sys.le_inf (le_trans (sys.inf_le_left _ _) hx) (le_trans (sys.inf_le_right _ _) hy)
end Scott1982.InfoSys
