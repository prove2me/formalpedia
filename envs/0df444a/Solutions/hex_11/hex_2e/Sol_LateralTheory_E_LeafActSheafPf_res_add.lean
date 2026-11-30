-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.res_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:40.995286+00:00
-- url     : https://prove2.me/submissions/665ed886-4a40-494c-aa6b-24ebf9d25708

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
theorem _root_.solution (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (y z : Sec F U) :
    Sec.res g (y + z) = Sec.res g y + Sec.res g z := map_add (F.obj.map g.op).hom y z
end LateralTheory.E.LeafActSheafPf
