-- Prove2me | Definitions.hex_ca.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomExistsOfNoetherian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomExistsOfNoetherian
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:16.082273+00:00
-- url     : https://prove2.me/theorems/cad62944-4915-56f5-9a7b-04a84663839b
-- title:
--   Lift Hom Exists Of Noetherian
-- statement:
--   Definitions and structural lemmas for Lift Hom Exists Of Noetherian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftHomExistsOfNoetherian.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_85.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHomReductionDescendsFinitelyGeneratedStatement
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushMemLiftFilOfInjectiveStatement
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
namespace GlobalTheory
end GlobalTheory


