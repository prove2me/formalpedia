-- Prove2me | Definitions.hex_da.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyChainArcWitnessUniversalFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyChainArcWitnessUniversalFamilyStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:32.59622+00:00
-- url     : https://prove2.me/theorems/da8e0a41-3f3a-59cd-905e-95f43b44267d
-- title:
--   Nonempty Chain Arc Witness Universal Family Statement
-- statement:
--   Definitions and structural lemmas for Nonempty Chain Arc Witness Universal Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyChainArcWitnessUniversalFamilyStatement.lean

import Mathlib
import Definitions.hex_28.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyChainArcWitnessUniversalFamily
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


