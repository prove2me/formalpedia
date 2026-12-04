-- Prove2me | Definitions.hex_ba.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LevelPointsOfArcEqPeriodDivLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LevelPointsOfArcEqPeriodDivLevelStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:50.46719+00:00
-- url     : https://prove2.me/theorems/ba42193d-17f2-5459-a729-d0268236d77e
-- title:
--   Level Points Of Arc Eq Period Div Level Statement
-- statement:
--   Definitions and structural lemmas for Level Points Of Arc Eq Period Div Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LevelPointsOfArcEqPeriodDivLevelStatement.lean

import Mathlib
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LevelPointsOfArcEqPeriodDivLevel
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries


