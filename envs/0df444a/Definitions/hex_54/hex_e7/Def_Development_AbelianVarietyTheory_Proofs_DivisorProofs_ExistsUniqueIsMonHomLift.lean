-- Prove2me | Definitions.hex_54.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsMonHomLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsMonHomLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T02:11:34.221242+00:00
-- url     : https://prove2.me/theorems/54e71275-29a5-5f8f-92b5-a5a431ee15e1
-- title:
--   Exists Unique Is Mon Hom Lift
-- statement:
--   Definitions and structural lemmas for Exists Unique Is Mon Hom Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsMonHomLift.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_fe.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqCompSectionOfProperSmoothNilpotentRigidity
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
namespace GlobalTheory.HomLift
end GlobalTheory.HomLift


