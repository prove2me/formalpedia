-- Prove2me | solution 1 for DirectedMap.coe_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:24.780955+00:00
-- url     : https://prove2.me/submissions/7cf59b79-96dc-4514-b142-a5ba2456c8cd

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
namespace DirectedMap
theorem _root_.solution {F : Type*} [FunLike F α β] [DirectedMapClass F α β] (f : F) : ⇑(f : D(α, β)) = f := rfl
end DirectedMap
