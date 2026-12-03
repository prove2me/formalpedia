-- Prove2me | Definitions.hex_2f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelIsometryOfDenseGeometricPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelIsometryOfDenseGeometricPointsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:11:05.666666+00:00
-- url     : https://prove2.me/theorems/2f1dcecb-fe10-5798-bf9c-5369479896d9
-- title:
--   Exists Level Isometry Of Dense Geometric Points Statement
-- statement:
--   Definitions and structural lemmas for Exists Level Isometry Of Dense Geometric Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsLevelIsometryOfDenseGeometricPointsStatement.lean

import Mathlib
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelIsometryOfDenseGeometricPoints
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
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


