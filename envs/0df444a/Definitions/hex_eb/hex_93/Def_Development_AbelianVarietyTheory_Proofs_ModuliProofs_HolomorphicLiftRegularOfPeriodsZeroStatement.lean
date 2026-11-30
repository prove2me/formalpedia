-- Prove2me | Definitions.hex_eb.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicLiftRegularOfPeriodsZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicLiftRegularOfPeriodsZeroStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:55:47.883419+00:00
-- url     : https://prove2.me/theorems/eb93b021-b41c-4a70-8222-525fcd5d6c92
-- title:
--   Holomorphic Lift Regular Of Periods Zero Statement
-- statement:
--   Definitions and structural lemmas for Holomorphic Lift Regular Of Periods Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HolomorphicLiftRegularOfPeriodsZeroStatement.lean

import Mathlib
import Definitions.hex_ca.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicLiftRegularOfPeriodsZero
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


