-- Prove2me | Definitions.hex_bf.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:58:35.364117+00:00
-- url     : https://prove2.me/theorems/bf44c318-6701-595b-970c-63a87ce76934
-- title:
--   Square Zero Lifting Of Noetherian Case
-- statement:
--   Definitions and structural lemmas for Square Zero Lifting Of Noetherian Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroLiftingOfNoetherianCase.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_bf.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsMonHomLiftStatement
import Definitions.hex_46.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCaseStatement
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomExistsOfNoetherianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SqLift
end GlobalTheory.SqLift


