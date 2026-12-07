-- Prove2me | solution 2 for LateralTheory.E.LeafLinePf.ofCatMap_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:01.306817+00:00
-- url     : https://prove2.me/submissions/2d760b56-3ef1-479d-9e11-f600f6b27111

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf
theorem solution (C : CommRingCat.{0} ⥤ Cat.{0,0}) : ofCatMap (𝟙 C) = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
