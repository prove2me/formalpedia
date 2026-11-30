-- Prove2me | Definitions.hex_97.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntermediateGrpPullbackAbelianScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntermediateGrpPullbackAbelianScheme
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:03.623327+00:00
-- url     : https://prove2.me/theorems/97b5ecc1-27ed-5ee7-b852-472779836df0
-- title:
--   Exists Intermediate Grp Pullback Abelian Scheme
-- statement:
--   Definitions and structural lemmas for Exists Intermediate Grp Pullback Abelian Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntermediateGrpPullbackAbelianScheme.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.SqLift
end GlobalTheory.SqLift


