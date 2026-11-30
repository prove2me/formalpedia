-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.KofI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:07:08.894787+00:00
-- url     : https://prove2.me/submissions/8604ff38-4a19-437a-9e9f-edb4c48ebec1

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_d8.hex_63.Thm_LateralTheory_E_ColimHensPf_phi_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}
namespace LateralTheory.E.ColimHensPf
theorem _root_.solution (c : Cocone D) (I : Ideal B) {j : J} {x : D.obj j} (hx : x ∈ I.map (β.app j).hom) :
    (c.ι.app j).hom x ∈ I.map (phi β c) := by
  have h : (c.ι.app j).hom.comp (β.app j).hom = phi β c := RingHom.ext (phi_eq β c j)
  have := Ideal.mem_map_of_mem (c.ι.app j).hom hx
  rwa [Ideal.map_map, h] at this
end LateralTheory.E.ColimHensPf
