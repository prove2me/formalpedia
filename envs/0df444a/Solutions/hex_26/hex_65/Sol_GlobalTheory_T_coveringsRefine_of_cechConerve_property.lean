-- Prove2me | solution 1 for GlobalTheory.T.coveringsRefine_of_cechConerve_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:05.907257+00:00
-- url     : https://prove2.me/submissions/d070075d-8b2e-4e70-b78a-231f969c2936

import Mathlib
import Definitions.hex_69.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringsRefineOfCechConerveProperty
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_a8.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringsRefineOfCechConervePropertyStatement
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_refines_of_coAug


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
theorem _root_.solution : ∀ (T : Type 1) [Category.{0} T] [HasFiniteWidePushouts T] (Cov : MorphismProperty T) (Q : ∀ (U : T) (X : CosimplicialObject T), ((CosimplicialObject.const T).obj U ⟶ X) → Prop), (∀ (U V : T) (g : U ⟶ V), Cov g → Q U _ (coAug g)) → Refines Cov Q := by
  first | (exact @GlobalTheory.refines_of_coAug) | (exact GlobalTheory.refines_of_coAug) | (intros; apply GlobalTheory.refines_of_coAug  <;> assumption)
end _root_.GlobalTheory.T
