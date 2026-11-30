-- Prove2me | solution 1 for LateralTheory.E.LeafLocPf.LocOver_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:10.223105+00:00
-- url     : https://prove2.me/submissions/a805bf64-9ce5-45a0-83cd-3b78e2d2b6ab

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocPf
namespace LateralTheory.E.LeafLocPf
theorem _root_.solution (hS : LocSec) (hL : LocSlice) : LocOver := by
  intro hy R _ X F G hi n
  obtain ⟨a⟩ := hS hy R X F n
  obtain ⟨b⟩ := hS hy R X G n
  obtain ⟨c⟩ := hL hy R X F G hi n
  exact ⟨(a.trans c).trans b.symm⟩
end LateralTheory.E.LeafLocPf
