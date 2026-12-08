-- Prove2me | solution 3 for BKAR.Forest.ActiveExtension.singletonGrowth_tailGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:20.829192+00:00
-- url     : https://prove2.me/submissions/dc55b69d-a1c8-4d15-8748-d519ebe26105

import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F : Forest V} {e : Edge V}
theorem solution (h : ActiveExtension F e) :
    h.singletonGrowth.tailGrowth = OrderedGrowth.nil h.forest := by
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
  | (try unfold h.singletonGrowth.tailGrowth; try unfold OrderedGrowth.nil; try unfold h.forest; first | rfl | ring | abel | norm_num | simp_all | grind)
