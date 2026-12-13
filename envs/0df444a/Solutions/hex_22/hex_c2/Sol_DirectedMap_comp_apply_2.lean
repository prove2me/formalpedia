-- Prove2me | solution 2 for DirectedMap.comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:35.114151+00:00
-- url     : https://prove2.me/submissions/053a4c0c-38c8-4713-b52d-887a3859d677

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(β, γ)) (g : D(α, β)) (a : α) : f.comp g a = f (g a) := by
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
  | (try unfold f.comp; first | rfl | simp_all | ring | omega | grind | aesop)
