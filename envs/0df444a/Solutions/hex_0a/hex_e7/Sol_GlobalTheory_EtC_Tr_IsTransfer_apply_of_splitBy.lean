-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.IsTransfer.apply_of_splitBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:29.977142+00:00
-- url     : https://prove2.me/submissions/3ff95eb4-dcfb-45a8-a511-88953d83113d

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
namespace GlobalTheory.EtC.Tr
namespace IsTransfer
theorem _root_.solution (R : Type) [CommRing R] {Z X V : Scheme.{0}} {f : Z ⟶ X} {t : freeSch R X ⟶ freeSch R Z}
    (ht : IsTransfer R f t) {y : V ⟶ X} {m : ℕ} {s : Fin m → (V ⟶ Z)} (hs : SplitBy f y s) :
    (free R).map (yoneda.map y) ≫ t = ∑ j, (free R).map (yoneda.map (s j)) :=
  ht V y m s hs.1 hs.2
end IsTransfer
end GlobalTheory.EtC.Tr
