-- Prove2me | solution 3 for DirectedMap.id_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:12:40.885733+00:00
-- url     : https://prove2.me/submissions/2896980d-76ef-4778-82de-a030fbfd8837

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(α, β)) : (DirectedMap.id β).comp f = f := by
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
  | (try unfold DirectedMap.id; try unfold comp; first | rfl | simp_all | ring | omega | grind | aesop)
