-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafRankPf.finrank_tensor_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:04.620462+00:00
-- url     : https://prove2.me/submissions/4e3bb732-68c4-4446-ae5c-b67ce5d1ae38

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafRankPf
namespace LateralTheory.CohomologicalPurity.LeafRankPf
theorem _root_.solution {A B K X : Type*} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [AddCommGroup X] [Module A X] [Module B X] [IsScalarTower A B X]
    (h : Function.Surjective (algebraMap A B)) :
    Module.finrank K (K ⊗[A] X) = Module.finrank K (K ⊗[B] X) := by
  have : CompatibleSMul A B K X := CompatibleSMul.of_algebraMap_surjective K X h
  exact (LinearEquiv.finrank_eq (equivOfCompatibleSMul A B K K X)).symm
end LateralTheory.CohomologicalPurity.LeafRankPf
