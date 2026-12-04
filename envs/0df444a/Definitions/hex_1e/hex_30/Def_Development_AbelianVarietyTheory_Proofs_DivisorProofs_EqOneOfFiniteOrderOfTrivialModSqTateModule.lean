-- Prove2me | Definitions.hex_1e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderOfTrivialModSqTateModule
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderOfTrivialModSqTateModule
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:14:09.921352+00:00
-- url     : https://prove2.me/theorems/1e305a89-d337-5eee-8a47-4cabbe9a2fff
-- title:
--   Eq One Of Finite Order Of Trivial Mod Sq Tate Module
-- statement:
--   Definitions and structural lemmas for Eq One Of Finite Order Of Trivial Mod Sq Tate Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfFiniteOrderOfTrivialModSqTateModule.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.MinkowskiTate
section Lemmas
variable {l : ℕ} {M : Type} [CommGroup M]
def Dv (k : ℕ) (t : Tate l M) : Prop := ∃ s : Tate l M, t = (l ^ k) • s
end Lemmas
end GlobalTheory.MinkowskiTate
namespace GlobalTheory.MinkowskiTate
section Endo
variable {l : ℕ} [Fact l.Prime] {M : Type} [CommGroup M]
end Endo
end GlobalTheory.MinkowskiTate


