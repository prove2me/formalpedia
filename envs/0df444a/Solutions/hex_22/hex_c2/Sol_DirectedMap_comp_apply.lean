-- Prove2me | solution 1 for DirectedMap.comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:40.93289+00:00
-- url     : https://prove2.me/submissions/93da1f34-418a-4e31-970d-002de8fc96c2

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
namespace DirectedMap
theorem _root_.solution (f : D(β, γ)) (g : D(α, β)) (a : α) : f.comp g a = f (g a) := rfl
end DirectedMap
