-- Prove2me | solution 1 for GlobalTheory.T.locally_finite_presentation_of_etale_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:34.239771+00:00
-- url     : https://prove2.me/submissions/028837e1-3701-47ab-a9e3-11290018f364

import Mathlib
import Definitions.hex_a9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFinitePresentationOfEtaleCover
import Mathlib
import Definitions.hex_7b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFinitePresentationOfEtaleCoverStatement
import Theorems.hex_73.hex_8b.Thm_GlobalTheory_locallyOfFinitePresentation_of_etale_surjective_comp_finite_etale
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y Z : Scheme.{0}) (h : X ⟶ Y) (f : Y ⟶ Z), Etale h → Surjective h → Etale (h ≫ f) → IsFinite (h ≫ f) → IsSeparated f → LocallyOfFiniteType f → LocallyOfFinitePresentation f := by
  first | (exact @GlobalTheory.locallyOfFinitePresentation_of_etale_surjective_comp_finite_etale) | (exact GlobalTheory.locallyOfFinitePresentation_of_etale_surjective_comp_finite_etale) | (intros; apply GlobalTheory.locallyOfFinitePresentation_of_etale_surjective_comp_finite_etale  <;> assumption)
end _root_.GlobalTheory.T
