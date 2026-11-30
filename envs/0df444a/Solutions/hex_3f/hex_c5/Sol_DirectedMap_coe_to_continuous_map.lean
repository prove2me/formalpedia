-- Prove2me | solution 1 for DirectedMap.coe_to_continuous_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:24.314899+00:00
-- url     : https://prove2.me/submissions/f2e9ce08-db1c-481a-b0d2-1c28e25d877d

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
namespace DirectedMap
theorem _root_.solution (f : D(α, β)) : ⇑f.toContinuousMap = f := rfl
end DirectedMap
