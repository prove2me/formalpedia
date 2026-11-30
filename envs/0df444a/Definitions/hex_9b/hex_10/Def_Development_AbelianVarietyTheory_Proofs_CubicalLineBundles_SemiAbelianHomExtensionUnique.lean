-- Prove2me | Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:53:15.065801+00:00
-- url     : https://prove2.me/theorems/9b10ec91-2746-4908-b082-93391e326fa9
-- title:
--   Semi Abelian Hom Extension Unique
-- statement:
--   Definitions and structural lemmas for Semi Abelian Hom Extension Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/SemiAbelianHomExtensionUnique.lean

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory.DedekindExt
variable {X X' Y S : Scheme.{0}}
def Agree (φ : X' ⟶ X) (f : X' ⟶ Y) {W : Scheme.{0}} (i : W ⟶ X) (g : W ⟶ Y) : Prop :=
  ∀ (T : Scheme.{0}) (u : T ⟶ W) (u' : T ⟶ X'), u ≫ i = u' ≫ φ → u ≫ g = u' ≫ f
end GlobalTheory.DedekindExt
namespace GlobalTheory
open DedekindExt
end GlobalTheory


