-- Prove2me | solution 1 for GlobalTheory.T.hensel_smooth_section_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:16.013639+00:00
-- url     : https://prove2.me/submissions/2a6feb85-652b-4fef-9f98-7a575f3ea2e5

import Mathlib
import Definitions.hex_92.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselSmoothSectionLift
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_bc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselSmoothSectionLiftStatement
import Theorems.hex_82.hex_28.Thm_GlobalTheory_QuotLift_exists_section_lift
import Theorems.hex_d3.hex_e2.Thm_GlobalTheory_UT_ExactTerm_exists_section_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R₁ R : Type) [CommRing R₁] [IsLocalRing R₁] [IsNoetherianRing R₁] [CommRing R] [IsLocalRing R], IsAdicComplete (maximalIdeal R₁) R₁ → ∀ π : R₁ →+* R, Function.Surjective π → ∀ (U : Over (Sp R₁)), Smooth U.hom → ∀ x₀ : Sp R ⟶ U.left, x₀ ≫ U.hom = spMap π → ∃ x : Sp R₁ ⟶ U.left, x ≫ U.hom = 𝟙 _ ∧ spMap π ≫ x = x₀ := by
  first | exact @GlobalTheory.QuotLift.exists_section_lift | exact GlobalTheory.QuotLift.exists_section_lift | (intros; apply GlobalTheory.QuotLift.exists_section_lift <;> assumption)
end _root_.GlobalTheory.T
