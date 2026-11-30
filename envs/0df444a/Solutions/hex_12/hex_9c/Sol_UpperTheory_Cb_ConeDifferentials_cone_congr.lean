-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.cone_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:40.337136+00:00
-- url     : https://prove2.me/submissions/c1758b70-eec7-436e-a6f2-32011ac90db3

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {n : ℕ} {x x' : Sx (hoc Z) n W} {a a' : (Z.flip.obj W).Elements} (hx : x = x') (ha : a = a')
    (φ : a ⟶ (ch Z x).obj 0) (φ' : a' ⟶ (ch Z x').obj 0) : cone Z x a φ = cone Z x' a' φ' := by
  subst hx
  subst ha
  have ht : Quiver.IsThin (Z.flip.obj W).Elements := inferInstance
  rw [(ht _ _).elim φ φ']
end UpperTheory.Cb.ConeDifferentials
