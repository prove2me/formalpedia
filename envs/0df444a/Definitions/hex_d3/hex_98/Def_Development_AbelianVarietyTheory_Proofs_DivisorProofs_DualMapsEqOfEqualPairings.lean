-- Prove2me | Definitions.hex_d3.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapsEqOfEqualPairings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapsEqOfEqualPairings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:05.849471+00:00
-- url     : https://prove2.me/theorems/d398ab83-614b-58f0-9796-80c0fbc5b237
-- title:
--   Dual Maps Eq Of Equal Pairings
-- statement:
--   Definitions and structural lemmas for Dual Maps Eq Of Equal Pairings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMapsEqOfEqualPairings.lean

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GroupBplus.Closed
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {k : Type} [Field k]
  {t : SAB H (Sp k)} {p : ℕ} [Fact p.Prime] {GG : PDivGroup p k}
end GlobalTheory.GroupBplus.Closed


