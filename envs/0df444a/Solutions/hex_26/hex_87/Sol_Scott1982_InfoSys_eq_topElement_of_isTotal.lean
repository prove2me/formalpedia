-- Prove2me | solution 1 for Scott1982.InfoSys.eq_topElement_of_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:09:35.305936+00:00
-- url     : https://prove2.me/submissions/c31280a3-2b32-45c0-9362-a40c806dfb49

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
import Theorems.hex_23.hex_27.Thm_Scott1982_InfoSys_le_topElement

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (h : sys.AllConsistent) {x : sys.Element}
    (hx : sys.IsTotal x) : x = sys.topElement h :=
  le_antisymm (sys.le_topElement h x) (hx _ (sys.le_topElement h x))
end Scott1982.InfoSys
