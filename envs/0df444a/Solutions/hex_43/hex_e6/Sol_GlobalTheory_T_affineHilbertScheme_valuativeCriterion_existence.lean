-- Prove2me | solution 1 for GlobalTheory.T.affineHilbertScheme_valuativeCriterion_existence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:49.160961+00:00
-- url     : https://prove2.me/submissions/7cb02f34-ae62-40b9-a094-9c84c3549ef3

import Mathlib
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeValuativeCriterionExistence
import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_41.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeValuativeCriterionExistenceStatement
import Theorems.hex_84.hex_46.Thm_GlobalTheory_HilbAff_valuativeExistence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B] (r : ℕ) (H : Scheme.{0}) (R : (GlobalTheory.HilbAff.functor A B r).RepresentableBy H), ValuativeCriterion.Existence (R.homEquiv (𝟙 H)).1 := by
  first | (exact @GlobalTheory.HilbAff.valuativeExistence) | (exact GlobalTheory.HilbAff.valuativeExistence) | (intros; apply GlobalTheory.HilbAff.valuativeExistence  <;> assumption)
end _root_.GlobalTheory.T
