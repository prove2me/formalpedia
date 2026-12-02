-- Prove2me | solution 1 for GlobalTheory.T.of_etaleCohomologyEquivalence_diagram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:38:26.211327+00:00
-- url     : https://prove2.me/submissions/b30f1f37-c529-4b78-b269-4302b7633280

import Mathlib
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfEtaleCohomologyEquivalenceDiagram
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfEtaleCohomologyEquivalenceDiagramStatement
import Theorems.hex_74.hex_e5.Thm_GlobalTheory_EtC_ContCone_iff_of_eqv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (I : Type) [SmallCategory I] [IsCofiltered I] (G G' : I ⥤ Spc) (c : Cone G) (c' : Cone G') (α : G ⟶ G') (β : c.pt ⟶ c'.pt), (∀ i, c.π.app i ≫ α.app i = β ≫ c'.π.app i) → (∀ i, Eqv R (α.app i) F) → Eqv R β F → (ContCone R F c ↔ ContCone R F c') := by
  first | (exact @GlobalTheory.EtC.ContCone.iff_of_eqv) | (exact GlobalTheory.EtC.ContCone.iff_of_eqv) | (intros; apply GlobalTheory.EtC.ContCone.iff_of_eqv  <;> assumption)
end _root_.GlobalTheory.T
