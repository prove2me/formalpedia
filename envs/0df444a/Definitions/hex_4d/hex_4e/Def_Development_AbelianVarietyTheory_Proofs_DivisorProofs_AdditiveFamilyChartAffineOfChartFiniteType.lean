-- Prove2me | Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyChartAffineOfChartFiniteType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyChartAffineOfChartFiniteType
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T08:44:04.545502+00:00
-- url     : https://prove2.me/theorems/4d4edf32-5bb9-5184-b333-117748048b33
-- title:
--   Additive Family Chart Affine Of Chart Finite Type
-- statement:
--   Definitions and structural lemmas for Additive Family Chart Affine Of Chart Finite Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyChartAffineOfChartFiniteType.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAdditiveLineBundleFamilyAffineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.DualApprox
end GlobalTheory.DualApprox


