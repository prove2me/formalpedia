-- Prove2me | Definitions.hex_1d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSumShiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSumShiftStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:24.817477+00:00
-- url     : https://prove2.me/theorems/1de4b7e7-1a9e-4c5d-8ea8-7577b095f1e0
-- title:
--   Theta Sum Shift Statement
-- statement:
--   Definitions and structural lemmas for Theta Sum Shift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSumShiftStatement.lean

import Mathlib
import Definitions.hex_9e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSumShift
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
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


