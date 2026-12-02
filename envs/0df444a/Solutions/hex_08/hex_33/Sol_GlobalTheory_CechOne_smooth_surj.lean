-- Prove2me | solution 1 for GlobalTheory.CechOne.smooth_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:55:51.656211+00:00
-- url     : https://prove2.me/submissions/fea02a78-b9e6-4fa2-97e3-b6d09ee8c0ed

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms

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
theorem _root_.solution [Algebra.Etale A B] [Module.FaithfullyFlat A B] : Smooth (fB A B) ∧ Surjective (fB A B) := by
  have he : Etale (fB A B) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    first
    | exact RingHom.etale_algebraMap.2 inferInstance
    | exact (RingHom.etale_algebraMap_iff).2 inferInstance
    | exact inferInstance
  refine ⟨inferInstance, ?_⟩
  have := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A B))).2 ?_
  · exact this.2
  · first
    | exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
    | exact inferInstance
end GlobalTheory.CechOne
