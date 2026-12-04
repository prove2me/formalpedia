-- Prove2me | Definitions.hex_8d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GenericPointsConstantPointsFormalSumValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GenericPointsConstantPointsFormalSumValuesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:41.05846+00:00
-- url     : https://prove2.me/theorems/8da9e3f4-0e66-580c-aa3f-e21371c27a5b
-- title:
--   Generic Points Constant Points Formal Sum Values Statement
-- statement:
--   Definitions and structural lemmas for Generic Points Constant Points Formal Sum Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GenericPointsConstantPointsFormalSumValuesStatement.lean

import Mathlib
import Definitions.hex_51.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GenericPointsConstantPointsFormalSumValues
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


