-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.dbl_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:44:30.670394+00:00
-- url     : https://prove2.me/submissions/dc242342-a3cd-4999-bda7-c5aaecbec6b0

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Theorems.hex_06.hex_3d.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_dbl_hom_ext
import Theorems.hex_45.hex_8b.Thm_LateralTheory_CohomologicalPurity_Thom_inl_map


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP
namespace LateralTheory.CohomologicalPurity.Thom.ExcP
theorem _root_.solution {P'' P' P : Arrow Spc} (α : P'' ⟶ P') (β : P' ⟶ P) :
    dbl.map (α ≫ β) = dbl.map α ≫ dbl.map β := by
  apply dbl_hom_ext
  · rw [inl_map, ← Category.assoc, inl_map, Category.assoc, inl_map, Arrow.comp_right, Category.assoc]
  · rw [dbl.inr_map, ← Category.assoc, dbl.inr_map, Category.assoc, dbl.inr_map, Arrow.comp_right, Category.assoc]
end LateralTheory.CohomologicalPurity.Thom.ExcP
