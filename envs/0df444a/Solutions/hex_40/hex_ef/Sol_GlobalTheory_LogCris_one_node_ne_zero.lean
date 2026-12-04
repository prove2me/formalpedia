-- Prove2me | solution 1 for GlobalTheory.LogCris.one_node_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:39:30.609018+00:00
-- url     : https://prove2.me/submissions/6689a034-4057-48ea-9ada-02ad4d2881f0

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Theorems.hex_0e.hex_71.Thm_GlobalTheory_CatH_oneH_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.LogCris
variable {b : Base} (L : b.Fun)
variable {L}
namespace GlobalTheory.LogCris
theorem _root_.solution : (one Ex.nodeL : H Ex.nodeL 0) ≠ 0 :=
  CatH.oneH_ne_zero _ (ComposableArrows.mk₀ Ex.T) (one_ne_zero (α := Ex.D))
end GlobalTheory.LogCris
