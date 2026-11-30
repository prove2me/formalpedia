-- Prove2me | Definitions.hex_9c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateConesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateConesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:59.827057+00:00
-- url     : https://prove2.me/theorems/9cbebacc-0cae-503d-a36a-f6e85ae5150b
-- title:
--   Exists Iso Of Equal Coordinate Cones Statement
-- statement:
--   Definitions and structural lemmas for Exists Iso Of Equal Coordinate Cones Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsIsoOfEqualCoordinateConesStatement.lean

import Mathlib
import Definitions.hex_db.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateCones
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory


