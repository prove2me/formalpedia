-- Prove2me | solution 1 for UpperTheory.Cb.hocolimAugmentation_injective_of_purity_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:17:18.371936+00:00
-- url     : https://prove2.me/submissions/cfb5369a-d475-4522-ac74-ee5950921ca6

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_92.hex_66.Thm_UpperTheory_Cb_ConeDifferentials_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.CohomologicalPurity.LeafAW → LateralTheory.CohomologicalPurity.LeafBd → LateralTheory.CohomologicalPurity.LeafExc → LateralTheory.CohomologicalPurity.LeafHens → LateralTheory.CohomologicalPurity.LeafIndExc → LateralTheory.CohomologicalPurity.LeafThom → LateralTheory.CohomologicalPurity.LeafChart → LateralTheory.CohomologicalPurity.LeafCl → LateralTheory.CohomologicalPurity.TubeCut.EtaleAugInjAt :=
  fun _ _ _ _ _ _ _ _ => UpperTheory.Cb.ConeDifferentials.main
end UpperTheory.Cb
