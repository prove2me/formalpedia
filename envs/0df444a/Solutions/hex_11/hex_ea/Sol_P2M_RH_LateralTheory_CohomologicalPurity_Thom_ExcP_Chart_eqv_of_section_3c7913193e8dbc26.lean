-- Prove2me | solution 1 for P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_section_3c7913193e8dbc26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:20.305286+00:00
-- url     : https://prove2.me/submissions/14f1ae13-b751-4fa8-9eea-a8fce48c0d01

import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution (R : Type) [CommRing R] {E E' : Spc} (g : E ⟶ E') (s : E' ⟶ E) (F : Shv R)
    (h : g ≫ s = 𝟙 _) (hs : Eqv R s F) : Eqv R g F := by
  intro n
  have hid : ∀ x, pull R g F n (pull R s F n x) = x := fun x => by rw [← pull_comp, h, pull_id]
  have hsurj : Function.Surjective (pull R g F n) := fun x => ⟨_, hid x⟩
  refine ⟨fun a b hab => ?_, hsurj⟩
  obtain ⟨a', rfl⟩ := (hs n).2 a
  obtain ⟨b', rfl⟩ := (hs n).2 b
  rw [hid, hid] at hab; rw [hab]
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
