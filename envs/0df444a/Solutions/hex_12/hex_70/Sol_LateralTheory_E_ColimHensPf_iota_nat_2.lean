-- Prove2me | solution 2 for LateralTheory.E.ColimHensPf.iota_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:55.154897+00:00
-- url     : https://prove2.me/submissions/9c331513-5003-415e-82eb-1fb93d4c419c

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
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
theorem solution (c : Cocone D) {j j' : J} (f : j ⟶ j') (x : D.obj j) :
    (c.ι.app j').hom ((D.map f).hom x) = (c.ι.app j).hom x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
