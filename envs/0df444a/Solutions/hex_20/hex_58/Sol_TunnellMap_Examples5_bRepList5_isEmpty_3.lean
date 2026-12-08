-- Prove2me | solution 3 for TunnellMap.Examples5.bRepList5_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:20.558585+00:00
-- url     : https://prove2.me/submissions/983ba3b7-7202-4083-9e25-46e53a0e2ec4

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
theorem solution : (bRepList 5).isEmpty = true := by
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
  | (try unfold bRepList; try unfold isEmpty; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
