-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.char_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:55:47.334309+00:00
-- url     : https://prove2.me/submissions/57ab4bef-3e61-44a5-a8c4-09627624c58b

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution (s : Pattern) : char ∅ s = 1 := by
  simp [char, charZ]
end SoberonConvexBody.Walsh4
