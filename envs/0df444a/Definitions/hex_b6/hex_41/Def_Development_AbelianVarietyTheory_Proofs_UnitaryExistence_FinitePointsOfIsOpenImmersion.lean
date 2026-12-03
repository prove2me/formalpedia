-- Prove2me | Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsOfIsOpenImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsOfIsOpenImmersion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:10.80396+00:00
-- url     : https://prove2.me/theorems/b641a584-66d9-5f7c-8267-ba081861c442
-- title:
--   Finite Points Of Is Open Immersion
-- statement:
--   Definitions and structural lemmas for Finite Points Of Is Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FinitePointsOfIsOpenImmersion.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsAbelianVarietyOfNoTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
namespace GlobalTheory.AbelianSubgroupFinite
end GlobalTheory.AbelianSubgroupFinite


