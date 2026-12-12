-- Prove2me | Definitions.hex_ad.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenMulPointOnPullbackContainingClosedFibr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenMulPointOnPullbackContainingClosedFibr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:55:37.005575+00:00
-- url     : https://prove2.me/theorems/ade8460d-a805-5eaf-8e35-bbe71c5f085d
-- title:
--   Exists Open Mul Point On Pullback Containing Closed Fibr
-- statement:
--   Definitions and structural lemmas for Exists Open Mul Point On Pullback Containing Closed Fibr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenMulPointOnPullbackContainingClosedFibr.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Mum
end GlobalTheory.Mum


