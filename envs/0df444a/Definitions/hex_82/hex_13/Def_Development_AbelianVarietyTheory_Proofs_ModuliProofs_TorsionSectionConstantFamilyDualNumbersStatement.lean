-- Prove2me | Definitions.hex_82.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionConstantFamilyDualNumbersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionConstantFamilyDualNumbersStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:29:40.116801+00:00
-- url     : https://prove2.me/theorems/82135c58-3f24-4026-8060-103ba4b2f4a4
-- title:
--   Torsion Section Constant Family Dual Numbers Statement
-- statement:
--   Definitions and structural lemmas for Torsion Section Constant Family Dual Numbers Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionSectionConstantFamilyDualNumbersStatement.lean

import Mathlib
import Definitions.hex_97.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionConstantFamilyDualNumbers
import Definitions.hex_89.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSymm
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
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
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS


