-- Prove2me | solution 3 for TunnellMap.LagrangeGaussTests.lgQuot_nontie_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:10.170577+00:00
-- url     : https://prove2.me/submissions/13a08765-3318-4f14-9141-2a43514612ab

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : lgQuot ⟨1, 2, 0⟩ ⟨-1, -1, 0⟩ = -1 := by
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
  | (try unfold lgQuot; first | rfl | ring | abel | norm_num | simp_all | grind)
