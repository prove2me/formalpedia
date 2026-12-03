-- Prove2me | solution 1 for GlobalTheory.T.exists_point_algClosure_residueField_of_integral_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:31:05.998153+00:00
-- url     : https://prove2.me/submissions/ccd7c298-17d5-4f51-a328-23f080fd5a2f

import Mathlib
import Definitions.hex_a2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointAlgClosureResidueFieldOfIntegralSurje
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointAlgClosureResidueFieldOfIntegralSurjeStatement
import Theorems.hex_8e.hex_dc.Thm_GlobalTheory_exists_point_algClosure_residueField_of_isIntegralHom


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
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsLocalRing A] (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of A)),
    IsIntegralHom g → Surjective g → ∃ s : Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField A))) ⟶ Y,
    s ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A (AlgebraicClosure (IsLocalRing.ResidueField A)))) := by
  first | exact @GlobalTheory.exists_point_algClosure_residueField_of_isIntegralHom | exact GlobalTheory.exists_point_algClosure_residueField_of_isIntegralHom | (intros; apply GlobalTheory.exists_point_algClosure_residueField_of_isIntegralHom <;> assumption)
end _root_.GlobalTheory.T
