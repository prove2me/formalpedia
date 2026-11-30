-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.aug_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:37.527143+00:00
-- url     : https://prove2.me/submissions/0a642884-2f44-4fef-b078-746aa7e33b71

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) {X : Scheme.{0}} (c : ∀ j, D.obj j ⟶ X)
    (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) {T : Scheme.{0}ᵒᵖ} {n : ℕ} (s : Sx (hoc (D ⋙ yoneda)) n T) :
    pa (D ⋙ yoneda) (aug _ hc) T n s =
      (show T.unop ⟶ D.obj ((ch _ s).obj 0).1 from ((ch _ s).obj 0).2) ≫ c ((ch _ s).obj 0).1 := rfl
end UpperTheory.Cb.ConeDifferentials
