-- Prove2me | Definitions.hex_fe.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxNest
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxNest
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:32:48.396297+00:00
-- url     : https://prove2.me/theorems/fe432cd4-3c34-50df-bab6-b93ceaf2f3aa
-- title:
--   Twist Tx Nest
-- statement:
--   Definitions and structural lemmas for Twist Tx Nest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistTxNest.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.TwNest
section
variable {O : Type} [CommRing O] {N : NumD O} {k : ℕ} (β : N.Form k) (u : Oˣ)
def Mult (t : N.X → Oˣ) (g : N.Gt) (g' : (N.twist β u).Gt) : Prop :=
  g'.b = g.b ∧ ∀ z : N.X, g'.s z = g.s z * t z
variable {β u}
end
end GlobalTheory.Ex.TwNest
namespace GlobalTheory.Ex
end GlobalTheory.Ex


