-- Prove2me | solution 1 for GlobalTheory.Et.isZero_freeOn_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:53:58.99001+00:00
-- url     : https://prove2.me/submissions/41b7804c-4e04-444f-acfd-b850f273e6c1

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_95.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubsingletonObjOfIsEmpty
import Theorems.hex_40.hex_6a.Thm_GlobalTheory_Et_subsingleton_obj_of_isEmpty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.Et
theorem _root_.solution (X : Scheme.{0}) [IsEmpty X] : IsZero ((freeOn R).obj X) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((sheafificationAdjunction Scheme.proetaleTopology.{0} (ModuleCat.{1} (ULift.{1} R))).homEquiv
    (uliftYoneda.{1}.obj X ⋙ ModuleCat.free (ULift.{1} R)) ((freeOn R).obj X)).injective
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases isEmpty_or_nonempty U.unop with hU | hU
  · exact (subsingleton_obj_of_isEmpty R ((freeOn R).obj X) U.unop).elim _ _
  · have : IsEmpty (ULift.{1} (U.unop ⟶ X)) :=
      ⟨fun f => IsEmpty.false (f.down.base (Classical.arbitrary U.unop))⟩
    have hs : Subsingleton (ULift.{1} (U.unop ⟶ X) →₀ ULift.{1} R) := inferInstance
    have hx : x = 0 := hs.elim x 0
    subst hx
    simp
end GlobalTheory.Et
