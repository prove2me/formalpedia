-- Prove2me | solution 1 for Scott1982.InfoSys.entSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:08:51.662432+00:00
-- url     : https://prove2.me/submissions/acf106f3-ab6a-4d4d-919e-ac853b405798

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
universe u
variable {α : Type u} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (u : Finset α) : sys.EntSet u (∅ : Finset α) := by
  intro X hX
  exact False.elim (Finset.notMem_empty X hX)
end Scott1982.InfoSys
