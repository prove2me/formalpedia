-- Prove2me | Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScalingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScalingStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:20:59.187943+00:00
-- url     : https://prove2.me/theorems/88510ffb-e346-5154-9e6f-9b286a48e3d4
-- title:
--   Exists Primitive Scaling Statement
-- statement:
--   Definitions and structural lemmas for Exists Primitive Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPrimitiveScalingStatement.lean

import Mathlib
import Definitions.hex_67.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScaling
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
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


