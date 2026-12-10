-- Prove2me | Definitions.hex_15.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchemePresentingSquareZeroSmoothLiftSystemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchemePresentingSquareZeroSmoothLiftSystemStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:33:56.70896+00:00
-- url     : https://prove2.me/theorems/152bbb3a-022c-5a48-ac0a-74215f66bd75
-- title:
--   Exists Scheme Presenting Square Zero Smooth Lift System Statement
-- statement:
--   Definitions and structural lemmas for Exists Scheme Presenting Square Zero Smooth Lift System Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchemePresentingSquareZeroSmoothLiftSystemStatement.lean

import Mathlib
import Definitions.hex_36.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchemePresentingSquareZeroSmoothLiftSystem
import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory


