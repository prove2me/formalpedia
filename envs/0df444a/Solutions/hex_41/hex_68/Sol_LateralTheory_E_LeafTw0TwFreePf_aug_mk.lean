-- Prove2me | solution 1 for LateralTheory.E.LeafTw0TwFreePf.aug_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:39:16.789367+00:00
-- url     : https://prove2.me/submissions/4451a845-5017-41cf-93ba-fd5b50e5904a

import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
import Definitions.hex_46.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0TwFreeOf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0TwFreePf
namespace LateralTheory.E.LeafTw0TwFreePf
theorem _root_.solution (q : ℕ) (A : CommRingCat.{0}) (ζ : Prim q A) :
    aug q A (Submodule.Quotient.mk (Finsupp.single ζ 1)) = 1 := by
  show Finsupp.linearCombination (ULift.{1} (ZMod q)) (fun _ => (1 : ULift.{1} (ZMod q))) (Finsupp.single ζ 1) = 1
  rw [Finsupp.linearCombination_single, one_smul]
end LateralTheory.E.LeafTw0TwFreePf
