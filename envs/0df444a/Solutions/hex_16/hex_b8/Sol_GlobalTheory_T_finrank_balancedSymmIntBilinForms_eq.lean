-- Prove2me | solution 1 for GlobalTheory.T.finrank_balancedSymmIntBilinForms_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:44:07.508363+00:00
-- url     : https://prove2.me/submissions/3185e96d-bd3c-4f63-9adc-127562534657

import Mathlib
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedSymmIntBilinFormsEq
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_c4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedSymmIntBilinFormsEqStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_73.hex_b4.Thm_GlobalTheory_BalRank_finrank_balForms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X], Module.finrank ℤ (balForms H.bar X) = Module.finrank ℚ E / 2 * Module.finrank (𝓞 E) X * Module.finrank (𝓞 E) X := by
  first | exact @GlobalTheory.BalRank.finrank_balForms | exact GlobalTheory.BalRank.finrank_balForms | (intros; apply GlobalTheory.BalRank.finrank_balForms <;> assumption)
end _root_.GlobalTheory.T
