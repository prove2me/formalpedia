-- Prove2me | solution 1 for Scott1982.InfoSys.proposition_2_3_i
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:09.319237+00:00
-- url     : https://prove2.me/submissions/937779da-d03d-46fe-a664-bc54666e7c9a

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution : sys.EntSet ∅ ({sys.bot} : Finset α) := by
  intro X hX
  rw [Finset.mem_singleton] at hX
  subst hX
  exact sys.ent_bot sys.con_empty
end Scott1982.InfoSys
