-- Prove2me | solution 1 for GlobalTheory.CechOne.val_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:59:53.098534+00:00
-- url     : https://prove2.me/submissions/bb20d9bb-663e-4d44-9693-3be96020ecc2

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Theorems.hex_6b.hex_94.Thm_GlobalTheory_CechOne_freePresheaf_obj_map_freeMk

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
theorem _root_.solution (R : Type) [CommRing R] {P : PSh} {F : Shv R} (s : (free R).obj P ⟶ F) {U V : Scheme.{0}} (g : V ⟶ U)
    (x : P.obj (op U)) : val s V (P.map g.op x) = Sec.pull g (val s U x) := by
  unfold val freeGen Sec.pull
  have h1 : ((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op V)).hom
      ((((freeP R).obj P).map g.op).hom (ModuleCat.freeMk (ULift.up x))) =
      ((sheafify Scheme.etaleTopology ((freeP R).obj P)).map g.op).hom
        (((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op U)).hom (ModuleCat.freeMk (ULift.up x))) :=
    congrArg (fun φ => φ.hom (ModuleCat.freeMk (ULift.up x)))
      ((toSheafify Scheme.etaleTopology ((freeP R).obj P)).naturality g.op)
  rw [freePresheaf_obj_map_freeMk] at h1
  erw [h1]
  exact congrArg (fun φ => φ.hom (((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op U)).hom
    (ModuleCat.freeMk (ULift.up x)))) (s.hom.naturality g.op)
end GlobalTheory.CechOne
