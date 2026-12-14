-- Prove2me | solution 2 for DirectedMap.comp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:48.54162+00:00
-- url     : https://prove2.me/submissions/c0fc07ab-abc4-4bb2-8fb6-512893622c66

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(γ, δ)) (g : D(β, γ)) (h : D(α, β)) :
  (f.comp g).comp h = f.comp (g.comp h) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold f.comp; try unfold comp; try unfold g.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
