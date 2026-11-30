-- Prove2me | solution 1 for PositivityTheory.HtPt.Mi.flat_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:55:27.892789+00:00
-- url     : https://prove2.me/submissions/fe9285c5-1238-4dae-9419-edd7d36ab67a

import Mathlib
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormallyUnramifiedOfCompOfEtaleOfSurjective
import Definitions.hex_f3.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MiOpen
import Theorems.hex_71.hex_c9.Thm_GlobalTheory_faithfullyFlat_stalkMap_of_flat
import Theorems.hex_b0.hex_22.Thm_GlobalTheory_ringHom_flat_of_comp_faithfullyFlat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mi
namespace PositivityTheory.HtPt.Mi
theorem _root_.solution {X Z : Scheme.{0}} (f : X ⟶ Z)
    (h : ∀ x : X, ∃ (W : Scheme.{0}) (g : W ⟶ X) (w : W), g w = x ∧ Flat g ∧ Flat (g ≫ f)) : Flat f := by
  refine Flat.of_stalkMap f fun x => ?_
  obtain ⟨W, g, w, rfl, _, _⟩ := h x
  have h := Flat.stalkMap (g ≫ f) w
  rw [Scheme.Hom.stalkMap_comp] at h
  exact GlobalTheory.ringHom_flat_of_comp_faithfullyFlat (GlobalTheory.faithfullyFlat_stalkMap_of_flat g w) h
end PositivityTheory.HtPt.Mi
