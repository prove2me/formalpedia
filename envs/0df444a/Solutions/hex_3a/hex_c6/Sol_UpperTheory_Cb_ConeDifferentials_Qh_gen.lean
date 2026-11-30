-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.Qh_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:11.286616+00:00
-- url     : https://prove2.me/submissions/f8da9a23-c32c-43ec-b7a1-2915acddf51f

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W) {R : Type} [CommRing R]
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {P : PSh} (e : P.obj T → (Z.flip.obj W).Elements) (y : P.obj T) :
    Qh (R := R) Z (T := T) e (gen (disc.obj P) 0 T y) = gen (hoc Z) 0 W (pt Z (e y)) := by
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
end UpperTheory.Cb.ConeDifferentials
