-- Prove2me | Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientPairingLevelPushEqPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientPairingLevelPushEqPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:26:05.584482+00:00
-- url     : https://prove2.me/theorems/5e0e7eaf-2c71-58fd-9fc3-6f5042decaa8
-- title:
--   Repr Mod Trivial Quotient Pairing Level Push Eq Pow
-- statement:
--   Definitions and structural lemmas for Repr Mod Trivial Quotient Pairing Level Push Eq Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientPairingLevelPushEqPow.lean

import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WpQTrivRight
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
namespace GlobalTheory.SympQ.PushPow
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
variable {O : Type} [CommRing O] (N : NumD O)
end GlobalTheory.SympQ.PushPow


