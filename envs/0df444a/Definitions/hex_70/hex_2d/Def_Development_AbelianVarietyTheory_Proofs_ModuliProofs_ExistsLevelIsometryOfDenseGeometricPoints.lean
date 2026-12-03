-- Prove2me | Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelIsometryOfDenseGeometricPoints
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelIsometryOfDenseGeometricPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:25.308064+00:00
-- url     : https://prove2.me/theorems/702d8b7d-a2fa-5a1a-8316-d32a61fc9386
-- title:
--   Exists Level Isometry Of Dense Geometric Points
-- statement:
--   Definitions and structural lemmas for Exists Level Isometry Of Dense Geometric Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsLevelIsometryOfDenseGeometricPoints.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_47.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteSchemeLatticeTorsionHomPrimitiveRootStatement
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.LevelSpread
end GlobalTheory.LevelSpread
namespace GlobalTheory
open LevelSpread
end GlobalTheory


