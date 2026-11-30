-- Prove2me | solution 1 for LateralTheory.E.LeafTwSecPf.LeafTwLB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:40:33.772718+00:00
-- url     : https://prove2.me/submissions/977498ac-99b3-44d3-a632-fcbf193a2da4

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwSecPf
namespace LateralTheory.E.LeafTwSecPf
theorem _root_.solution (hI : LeafTwInj) (hS : LeafTwSurj) : LeafTwLB := by
  intro q _ B _ ζ k
  haveI := hI q B ζ k
  haveI := hS q B ζ k
  exact (GrothendieckTopology.W_iff _ _).1 (GrothendieckTopology.W_of_isLocallyBijective _ _)
end LateralTheory.E.LeafTwSecPf
