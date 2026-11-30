-- Prove2me | solution 1 for GlobalTheory.T.sectionTensorPullbackRingHom_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:19.466959+00:00
-- url     : https://prove2.me/submissions/9bf965ed-713d-49fd-bfc2-53acd4c15938

import Mathlib
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijective
import Mathlib
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_35.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijectiveStatement
import Theorems.hex_cb.hex_e9.Thm_GlobalTheory_HilbAff_theta_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A)) (U : T.affineOpens), Function.Bijective (GlobalTheory.HilbAff.theta A B g U) := by
  first | (exact @GlobalTheory.HilbAff.theta_bijective) | (exact GlobalTheory.HilbAff.theta_bijective) | (intros; apply GlobalTheory.HilbAff.theta_bijective  <;> assumption)
end _root_.GlobalTheory.T
