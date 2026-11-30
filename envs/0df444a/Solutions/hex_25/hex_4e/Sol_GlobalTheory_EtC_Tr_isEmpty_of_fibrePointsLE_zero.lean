-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.isEmpty_of_fibrePointsLE_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:39.77835+00:00
-- url     : https://prove2.me/submissions/23e6a881-1f56-49f0-ab4d-d55c68c3472b

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_85.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsEmptyOfFibreFieldPointsCardLEZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
namespace GlobalTheory.EtC.Tr
theorem _root_.solution {Z X : Scheme.{0}} (f : Z ⟶ X) (h : FibrePointsLE f 0) :
    IsEmpty Z := by
  refine ⟨fun z => ?_⟩
  exact h (Z.residueField z) (Z.fromSpecResidueField z ≫ f) (fun _ => Z.fromSpecResidueField z)
    (fun _ => rfl) (fun a b _ => Fin.subsingleton_one.elim a b)
end GlobalTheory.EtC.Tr
