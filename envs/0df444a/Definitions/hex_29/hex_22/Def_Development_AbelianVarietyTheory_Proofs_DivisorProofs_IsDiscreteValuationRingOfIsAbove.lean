-- Prove2me | Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingOfIsAbove
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingOfIsAbove
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:39:13.672991+00:00
-- url     : https://prove2.me/theorems/29220a6c-69e6-5a85-a842-5048eec4e5f0
-- title:
--   Is Discrete Valuation Ring Of Is Above
-- statement:
--   Definitions and structural lemmas for Is Discrete Valuation Ring Of Is Above, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDiscreteValuationRingOfIsAbove.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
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
namespace GlobalTheory.AbVarRed
end GlobalTheory.AbVarRed


