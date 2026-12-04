-- Prove2me | Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSectionValuesFormalThetaSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSectionValuesFormalThetaSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:35.469865+00:00
-- url     : https://prove2.me/theorems/1b126dae-3ee7-5689-8bee-dd30636a009f
-- title:
--   Exists Section Values Formal Theta Sum Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Values Formal Theta Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSectionValuesFormalThetaSumStatement.lean

import Mathlib
import Definitions.hex_a1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSectionValuesFormalThetaSum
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


