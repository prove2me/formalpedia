-- Prove2me | solution 1 for FongoSync.Clock.observe_then_tick
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T08:02:04.367878+00:00
-- url     : https://prove2.me/submissions/394905ec-f87c-4ae4-9869-45470a1c3259


import Definitions.hex_73.hex_02.Def_FongoSync_Clock
import Theorems.hex_7e.hex_f4.Thm_FongoSync_Hlc_lt_of_before
import Theorems.hex_2b.hex_cd.Thm_FongoSync_Hlc_before_of_notAfter_of_before
import Theorems.hex_9a.hex_65.Thm_FongoSync_Clock_tick_before
import Theorems.hex_3f.hex_68.Thm_FongoSync_Clock_observe_notAfter

set_option autoImplicit false
open FongoSync
namespace FongoSync
namespace Clock
theorem _root_.solution (c : Clock) (remote : Hlc) (wall : Nat)
    (h : remote.encodable) : remote < ((c.observe remote).tick wall).1 :=
  Hlc.lt_of_before <| Hlc.before_of_notAfter_of_before
    ((c.observe_notAfter remote).2 h) ((c.observe remote).tick_before wall)
end Clock
end FongoSync
