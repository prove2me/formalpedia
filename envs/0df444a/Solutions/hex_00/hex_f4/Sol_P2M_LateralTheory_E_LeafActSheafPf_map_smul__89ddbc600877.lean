-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafActSheafPf_map_smul__89ddbc600877
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:35.701283+00:00
-- url     : https://prove2.me/submissions/e987d245-4185-4c0f-bdd2-4b0b42809e6d

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafActSheafPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (c : ULift.{1} R) (y : Sec F U) :
    Sec.map φ (c • y) = c • Sec.map φ y := map_smul (φ.hom.app (op U)).hom c y
end LateralTheory.E.LeafActSheafPf
