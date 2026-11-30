-- Prove2me | solution 1 for LateralTheory.E.E4.LeafPt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:04.21953+00:00
-- url     : https://prove2.me/submissions/199b8347-f6d7-41ba-8aef-6c3457a7fb50

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_f1.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtPf
import Theorems.hex_7f.hex_b5.Thm_LateralTheory_E_E4_leafPtIso
import Theorems.hex_72.hex_5b.Thm_LateralTheory_E_E4_finite_sp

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
open LateralTheory LateralTheory.E LateralTheory.E.E4
namespace LateralTheory.E.E4
theorem _root_.solution (h0 : H0TwistOverClosedField) : LeafPt := by
  intro hH q _ k _ _ hq X _ p _ hd n i
  have := leafPtIso k p hd
  haveI := finite_sp hH h0 q k hq n i
  refine Finite.of_injective (pull (ZMod q) (sch.map (inv p)) (tw q i) n) ?_
  intro x y hxy
  have key : ∀ z : Ht q (sch.obj X) n i,
      pull (ZMod q) (sch.map p) (tw q i) n (pull (ZMod q) (sch.map (inv p)) (tw q i) n z) = z := by
    intro z
    rw [← pull_comp, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, pull_id]
  rw [← key x, ← key y, hxy]
end LateralTheory.E.E4
