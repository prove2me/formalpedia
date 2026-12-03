-- Prove2me | solution 1 for GlobalTheory.T.exists_algebraMap_eq_of_faithfullyFlat_includeLeft_eq_includeRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T19:39:36.858076+00:00
-- url     : https://prove2.me/submissions/544fb10b-c24c-4e95-8080-baa03d37536c

import Mathlib
import Definitions.hex_a8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqI
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqIStatement
import Theorems.hex_2c.hex_e5.Thm_GlobalTheory_EtC_exists_algebraMap_eq_of_includeLeft_eq_includeRight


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
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] (b : B), (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) b = (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) b → ∃ a : A, algebraMap A B a = b := by
  first | (exact @GlobalTheory.EtC.exists_algebraMap_eq_of_includeLeft_eq_includeRight) | (exact GlobalTheory.EtC.exists_algebraMap_eq_of_includeLeft_eq_includeRight) | (intros; apply GlobalTheory.EtC.exists_algebraMap_eq_of_includeLeft_eq_includeRight  <;> assumption)
end _root_.GlobalTheory.T
