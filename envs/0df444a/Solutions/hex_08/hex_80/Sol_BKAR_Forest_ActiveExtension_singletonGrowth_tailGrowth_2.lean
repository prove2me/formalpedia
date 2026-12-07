-- Prove2me | solution 2 for BKAR.Forest.ActiveExtension.singletonGrowth_tailGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:46:44.97028+00:00
-- url     : https://prove2.me/submissions/f9fc64a7-74cc-466c-b94d-da73a9918e80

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
