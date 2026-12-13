-- Prove2me | solution 2 for DirectedMap.coe_to_continuous_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.511783+00:00
-- url     : https://prove2.me/submissions/53d2dc80-1972-4841-a2d4-5831604632b6

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
theorem solution (f : D(α, β)) : ⇑f.toContinuousMap = f := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold f.toContinuousMap; first | fun_prop | continuity | measurability | simp_all | aesop)
