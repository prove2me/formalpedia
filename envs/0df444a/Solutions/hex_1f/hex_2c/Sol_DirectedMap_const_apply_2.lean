-- Prove2me | solution 2 for DirectedMap.const_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:17.973485+00:00
-- url     : https://prove2.me/submissions/92235fd4-734b-47b2-b42b-75861924165d

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (b : β) (a : α) : const α b a = b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold const; first | rfl | simp_all | ring | omega | grind | aesop)
