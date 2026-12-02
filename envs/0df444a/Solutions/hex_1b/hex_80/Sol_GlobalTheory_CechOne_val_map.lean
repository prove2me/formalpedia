-- Prove2me | solution 1 for GlobalTheory.CechOne.val_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:59:51.125736+00:00
-- url     : https://prove2.me/submissions/600f2e42-930d-46da-bfc6-f9c61722a37e

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Theorems.hex_73.hex_05.Thm_GlobalTheory_CechOne_freePresheaf_map_freeMk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.CechOne
theorem _root_.solution (R : Type) [CommRing R] {P Q : PSh} {F : Shv R} (α : P ⟶ Q) (s : (free R).obj Q ⟶ F) (U : Scheme.{0})
    (x : P.obj (op U)) : val ((free R).map α ≫ s) U x = val s U (α.app (op U) x) := by
  unfold val freeGen
  have h : ((toSheafify Scheme.etaleTopology ((freeP R).obj Q)).app (op U)).hom
      ((((freeP R).map α).app (op U)).hom (ModuleCat.freeMk (ULift.up x))) =
      ((sheafifyMap Scheme.etaleTopology ((freeP R).map α)).app (op U)).hom
        (((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op U)).hom (ModuleCat.freeMk (ULift.up x))) :=
    congrArg (fun η => (η.app (op U)).hom (ModuleCat.freeMk (ULift.up x)))
      (toSheafify_naturality Scheme.etaleTopology ((freeP R).map α))
  rw [freePresheaf_map_freeMk] at h
  erw [h]
  rfl
end GlobalTheory.CechOne
