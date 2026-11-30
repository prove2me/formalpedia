-- Prove2me | solution 1 for Scott1982.Factoid26.consistent_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:12.025955+00:00
-- url     : https://prove2.me/submissions/39021c3b-6330-43d9-af33-5354547463ee

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_67.hex_1c.Def_Scott1982_Factoid26

set_option autoImplicit true
open Scott1982
open Scott1982.Factoid26
namespace Scott1982.Factoid26
theorem _root_.solution {A B : Type*} :
    Consistent (∅ : Finset (Token A B)) := by
  intro _a _b _b' hb _
  exact False.elim (Finset.notMem_empty _ hb)
end Scott1982.Factoid26
