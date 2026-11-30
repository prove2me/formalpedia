-- Prove2me | Definitions.hex_0c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionLiftSpecialFibreOfGenericRationalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionLiftSpecialFibreOfGenericRationalStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:15:04.133873+00:00
-- url     : https://prove2.me/theorems/0cde187a-d824-53aa-b008-429db423a92f
-- title:
--   Exists Torsion Lift Special Fibre Of Generic Rational Statement
-- statement:
--   Definitions and structural lemmas for Exists Torsion Lift Special Fibre Of Generic Rational Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorsionLiftSpecialFibreOfGenericRationalStatement.lean

import Mathlib
import Definitions.hex_85.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionLiftSpecialFibreOfGenericRational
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


