-- Prove2me | solution 1 for P2M_UpperTheory_Cb_ConeDifferentials_cone___one_e0df287b417c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:34.810128+00:00
-- url     : https://prove2.me/submissions/763045d2-c169-464a-8403-4cd5615d4d10

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_96.hex_85.Thm_UpperTheory_Cb_ConeDifferentials_sx_ext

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) 0 T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) : ((hoc Z).δ 1).app T (cone Z x e φ) = pt Z e := by
  apply sx_ext
  intro k
  rw [Fin.fin_one_eq_zero k]
  rfl
end UpperTheory.Cb.ConeDifferentials
