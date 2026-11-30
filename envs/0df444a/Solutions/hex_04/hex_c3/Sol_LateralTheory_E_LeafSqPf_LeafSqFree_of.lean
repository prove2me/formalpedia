-- Prove2me | solution 1 for LateralTheory.E.LeafSqPf.LeafSqFree_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:45.074989+00:00
-- url     : https://prove2.me/submissions/a2aa7d28-6839-41b5-a189-f61f4336763a

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSqPf
namespace LateralTheory.E.LeafSqPf
theorem _root_.solution (hSP : LeafSheafPush) (hFL : LeafFreeLoc) : LeafSqFree := by
  intro R _ P U E' E fst snd f _ g hpb h1 h2
  obtain ⟨hon, hker⟩ := hFL R fst snd f g hpb h1 h2
  have hw : (freeP R).map snd ≫ (freeP R).map g = (freeP R).map fst ≫ (freeP R).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp, hpb.w]
  exact hSP R _ _ _ _ hw hon hker
end LateralTheory.E.LeafSqPf
