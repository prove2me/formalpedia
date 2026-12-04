-- Prove2me | Definitions.hex_1f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCaseStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:06:38.394348+00:00
-- url     : https://prove2.me/theorems/1fac1b2d-21c0-53d9-9760-a7701d6d06f7
-- title:
--   Square Zero Lifting Of Noetherian Case Statement
-- statement:
--   Definitions and structural lemmas for Square Zero Lifting Of Noetherian Case Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroLiftingOfNoetherianCaseStatement.lean

import Mathlib
import Definitions.hex_bf.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCase
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory


