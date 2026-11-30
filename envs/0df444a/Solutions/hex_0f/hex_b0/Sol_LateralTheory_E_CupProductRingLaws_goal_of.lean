-- Prove2me | solution 1 for LateralTheory.E.CupProductRingLaws.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:21.951861+00:00
-- url     : https://prove2.me/submissions/8aaae3f6-5606-4afb-8494-1d7280f8b91b

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CupProductRingLaws
namespace LateralTheory.E.CupProductRingLaws
theorem _root_.solution (_hCup : LeafCupSpec) (_hTw : LeafTwPairExists) (_hTwU : LeafTwPairUnique) (_hKT : LeafKumTExists)
    (_hOne : LeafOneSpec) (_hKum : LeafKumSpec) (_hC1 : EtaleFirstChernClassRepresentedByChernCocycle)
    (h1 : LeafNatCup) (h2 : LeafNatOne) (h3 : EtaleFirstChernClassNaturalUnderPullback) (h4 : LeafNatKum) (h5 : LeafRingUnit) (h6 : LeafRingAssoc)
    (h7 : LeafRingComm) (h8 : LeafSupp) (h9 : ChernClassAdditive) (h10 : LeafAddKum) : LateralTheory.E.E8.CupUnitChernKummerLaws := by
  refine ⟨fun q _ => ⟨h1 q, h2 q, h3 q, h4 q⟩, fun q _ E => ⟨h5 q E, h6 q E, h7 q E⟩, h8, fun q _ => ⟨h9 q, h10 q⟩⟩
end LateralTheory.E.CupProductRingLaws
