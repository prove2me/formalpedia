-- Prove2me | Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:53:02.753596+00:00
-- url     : https://prove2.me/theorems/771172ef-9666-5104-a7b1-879d15c38605
-- title:
--   Is Adic Colimit Of Factor
-- statement:
--   Definitions and structural lemmas for Is Adic Colimit Of Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicColimitOfFactor.lean

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AdicColimit
variable {R : Type} [CommRing R] (I : Ideal R)
abbrev thickι (e : ℕ) (T : Over (Spec (CommRingCat.of R))) : (thickObj R I e T).left ⟶ T.left :=
  pullback.fst T.hom (thick R I e)
abbrev thickHom (e : ℕ) {T' T : Over (Spec (CommRingCat.of R))} (r : T' ⟶ T) :
    (thickObj R I e T').left ⟶ (thickObj R I e T).left :=
  ((Over.pullback (thick R I e)).map r).left
def IsAdicColimit (T : Over (Spec (CommRingCat.of R))) : Prop :=
  ∀ (X : Scheme.{0}) (f : ∀ e : ℕ, (thickObj R I e T).left ⟶ X), (∀ e, thickMap R I e T ≫ f (e + 1) = f e) →
    ∃! g : T.left ⟶ X, ∀ e, thickι I e T ≫ g = f e
instance mono_thick (e : ℕ) : Mono (thick R I e) := by
  have : IsClosedImmersion (thick R I e) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  infer_instance
instance mono_thickι (e : ℕ) (T : Over (Spec (CommRingCat.of R))) : Mono (thickι I e T) :=
  inferInstanceAs (Mono (pullback.fst T.hom (thick R I e)))
variable {I}
end GlobalTheory.AdicColimit


