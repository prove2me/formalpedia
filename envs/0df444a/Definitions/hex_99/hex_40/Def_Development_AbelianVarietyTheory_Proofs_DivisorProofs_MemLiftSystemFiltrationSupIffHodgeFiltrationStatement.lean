-- Prove2me | Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLiftSystemFiltrationSupIffHodgeFiltrationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLiftSystemFiltrationSupIffHodgeFiltrationStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:20:01.064478+00:00
-- url     : https://prove2.me/theorems/9940d6d9-96d6-55a8-9491-ce23d02e93c8
-- title:
--   Mem Lift System Filtration Sup Iff Hodge Filtration Statement
-- statement:
--   Definitions and structural lemmas for Mem Lift System Filtration Sup Iff Hodge Filtration Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLiftSystemFiltrationSupIffHodgeFiltrationStatement.lean

import Mathlib
import Definitions.hex_16.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLiftSystemFiltrationSupIffHodgeFiltration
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


