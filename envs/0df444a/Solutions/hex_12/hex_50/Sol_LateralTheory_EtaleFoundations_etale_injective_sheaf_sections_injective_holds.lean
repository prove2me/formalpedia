-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_injective_sheaf_sections_injective_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:35.666995+00:00
-- url     : https://prove2.me/submissions/6f9e7708-c1c9-43db-963d-5961ff4987f2

import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_60.hex_3c.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveSheafSectionsInjectiveHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.EtaleFoundations.TwResSecInj
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleInjectiveSheafSectionsInjective := by
  intro R _ M _ U
  have adj := (evaluationAdjunctionRight (ModuleCat.{1} (ULift.{1} R)) (op U)).comp
    (sheafificationAdjunction Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R)))
  have hI := Injective.injective_of_adjoint adj M
  exact Module.injective_module_of_injective_object (inj := hI) _ _
end LateralTheory.EtaleFoundations
