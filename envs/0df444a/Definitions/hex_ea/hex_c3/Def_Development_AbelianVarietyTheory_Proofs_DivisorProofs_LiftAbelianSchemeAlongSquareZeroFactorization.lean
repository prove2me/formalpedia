-- Prove2me | Definitions.hex_ea.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAbelianSchemeAlongSquareZeroFactorization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAbelianSchemeAlongSquareZeroFactorization
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T02:26:05.164137+00:00
-- url     : https://prove2.me/theorems/eac35805-8fe9-5355-8e01-f799627c2d9e
-- title:
--   Lift Abelian Scheme Along Square Zero Factorization
-- statement:
--   Definitions and structural lemmas for Lift Abelian Scheme Along Square Zero Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAbelianSchemeAlongSquareZeroFactorization.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfNilpotentReductionStatement
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeDividedPowerLiftTowerStatement
import Definitions.hex_be.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntermediateGrpPullbackAbelianSchemeStatement
import Definitions.hex_c7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCrystalTwoReductionsAgreeFiltrationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SqLift
end GlobalTheory.SqLift


