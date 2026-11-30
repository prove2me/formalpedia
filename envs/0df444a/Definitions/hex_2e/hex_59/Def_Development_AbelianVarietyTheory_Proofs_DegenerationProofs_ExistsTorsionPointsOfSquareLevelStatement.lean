-- Prove2me | Definitions.hex_2e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointsOfSquareLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointsOfSquareLevelStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:27:07.386852+00:00
-- url     : https://prove2.me/theorems/2e5954df-7ebf-4802-8601-8e3e76d2135b
-- title:
--   Exists Torsion Points Of Square Level Statement
-- statement:
--   Definitions and structural lemmas for Exists Torsion Points Of Square Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorsionPointsOfSquareLevelStatement.lean

import Mathlib
import Definitions.hex_09.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointsOfSquareLevel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal


