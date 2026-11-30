-- Prove2me | solution 1 for DirectedMap.const_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:27.445228+00:00
-- url     : https://prove2.me/submissions/9feabc81-a0a2-4832-94db-51cfb092447c

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
namespace DirectedMap
theorem _root_.solution (b : β) (a : α) : const α b a = b := rfl
end DirectedMap
