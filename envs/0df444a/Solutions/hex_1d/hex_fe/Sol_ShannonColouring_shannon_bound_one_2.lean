-- Prove2me | solution 2 for ShannonColouring.shannon_bound_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:49.736789+00:00
-- url     : https://prove2.me/submissions/3225d87f-f507-46f4-9495-8c3a0283cfc1

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : 3 * 1 / 2 = 1 := by 
  first | rfl | exact map_one _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
