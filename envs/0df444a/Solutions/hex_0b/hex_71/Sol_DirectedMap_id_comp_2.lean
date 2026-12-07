-- Prove2me | solution 2 for DirectedMap.id_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:14.54269+00:00
-- url     : https://prove2.me/submissions/e2a16b7b-d50c-4827-85dc-25e389760956

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(α, β)) : (DirectedMap.id β).comp f = f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
