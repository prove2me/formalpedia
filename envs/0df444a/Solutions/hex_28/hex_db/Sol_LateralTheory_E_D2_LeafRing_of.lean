-- Prove2me | solution 1 for LateralTheory.E.D2.LeafRing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:25.53413+00:00
-- url     : https://prove2.me/submissions/6b2f618b-fa98-43a6-9f81-77843ad447d1

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_24.hex_2b.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEvenCohomologyGradedCommRingOfCupRingAxioms
import Theorems.hex_60.hex_6b.Thm_LateralTheory_E_D2_etale_even_cohomology_graded_commRing_of_cup_ring_axioms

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
open LateralTheory LateralTheory.E LateralTheory.E.D2
namespace LateralTheory.E.D2
theorem _root_.solution (hn : LeafA6nat) (hr : LeafA6ring) : LeafRing := etale_even_cohomology_graded_commRing_of_cup_ring_axioms hn hr
end LateralTheory.E.D2
