-- Prove2me | solution 3 for ShannonColouring.shannon_bound_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:57.024809+00:00
-- url     : https://prove2.me/submissions/b7226357-8af1-4f6e-92f9-f84560742feb

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : 3 * 1 / 2 = 1 := by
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
