-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.pinv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:48.350662+00:00
-- url     : https://prove2.me/submissions/350118ba-8529-4f43-8f1a-084fdec8c292

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution {X : Scheme.{0}} (U : X.Opens) (c : H (ZMod q) (disc.obj (Qp U)) (tw q i) n) :
    pull _ (eD hB U).inv (tw q i) n c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h2 := congrArg (pull _ (eD hB U).hom (tw q i) n) h
    rwa [← pull_comp, Iso.hom_inv_id, pull_id, map_zero] at h2
  · intro h; rw [h, map_zero]
end LateralTheory.CohomologicalPurity.DictPf
