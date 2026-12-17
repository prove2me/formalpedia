-- Prove2me | Definitions.hex_61.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupSchemeDvrOfProperFibres
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupSchemeDvrOfProperFibres
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:12.311983+00:00
-- url     : https://prove2.me/theorems/610e4cbb-9522-5872-83ce-f92e99e2ec41
-- title:
--   Is Proper Smooth Conn Group Scheme Dvr Of Proper Fibres
-- statement:
--   Definitions and structural lemmas for Is Proper Smooth Conn Group Scheme Dvr Of Proper Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperSmoothConnGroupSchemeDvrOfProperFibres.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_a7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfProperSpecialFibreUniversallyOpenDvrStatement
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
namespace GlobalTheory.GoodRedProper
end GlobalTheory.GoodRedProper


