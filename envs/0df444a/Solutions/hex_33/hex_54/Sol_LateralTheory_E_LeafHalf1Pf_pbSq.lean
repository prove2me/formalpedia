-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.pbSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:44.345784+00:00
-- url     : https://prove2.me/submissions/6e81656e-7eef-401e-951e-784910563e11

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
namespace LateralTheory.E.LeafHalf1Pf
theorem _root_.solution {A B C : Spc} (f : A ⟶ C) (g : B ⟶ C) (n : ℕ) (X : Scheme.{0}) :
    IsPullback (((pullback.fst f g).app (op (SimplexCategory.mk n))).app (op X))
      (((pullback.snd f g).app (op (SimplexCategory.mk n))).app (op X))
      ((f.app (op (SimplexCategory.mk n))).app (op X)) ((g.app (op (SimplexCategory.mk n))).app (op X)) := by
  have h1 := (IsPullback.of_hasPullback f g).map ((evaluation SimplexCategoryᵒᵖ PSh).obj (op (SimplexCategory.mk n)))
  exact h1.map ((evaluation Scheme.{0}ᵒᵖ Type).obj (op X))
end LateralTheory.E.LeafHalf1Pf
