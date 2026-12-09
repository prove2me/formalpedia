-- Prove2me | Definitions.hex_08.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsAbelianSchemeSmoothLiftNilpotent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsAbelianSchemeSmoothLiftNilpotent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T21:03:16.996417+00:00
-- url     : https://prove2.me/theorems/08b72856-c0af-5a3a-a30c-22bf643f52a1
-- title:
--   Exists Grp Obj Is Abelian Scheme Smooth Lift Nilpotent
-- statement:
--   Definitions and structural lemmas for Exists Grp Obj Is Abelian Scheme Smooth Lift Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGrpObjIsAbelianSchemeSmoothLiftNilpotent.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_d6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfShearAutomorphismLiftNilpotentStatement
import Definitions.hex_d7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfFlatPullbackReductionStatement
import Definitions.hex_df.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperGeometricallyConnectedSmoothNilpotentLifStatement
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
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
namespace GlobalTheory.LiftGroupLaw
end GlobalTheory.LiftGroupLaw


