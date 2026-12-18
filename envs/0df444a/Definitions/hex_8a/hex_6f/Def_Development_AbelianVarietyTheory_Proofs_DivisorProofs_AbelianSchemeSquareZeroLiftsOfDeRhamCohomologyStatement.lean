-- Prove2me | Definitions.hex_8a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSquareZeroLiftsOfDeRhamCohomologyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSquareZeroLiftsOfDeRhamCohomologyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:20.107251+00:00
-- url     : https://prove2.me/theorems/8a6fec95-af7f-5965-8b6a-e644f3881ac1
-- title:
--   Abelian Scheme Square Zero Lifts Of De Rham Cohomology Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Square Zero Lifts Of De Rham Cohomology Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeSquareZeroLiftsOfDeRhamCohomologyStatement.lean

import Mathlib
import Definitions.hex_92.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSquareZeroLiftsOfDeRhamCohomology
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


