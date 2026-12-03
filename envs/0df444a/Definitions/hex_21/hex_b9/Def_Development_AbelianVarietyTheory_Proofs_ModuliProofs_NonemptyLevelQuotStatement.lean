-- Prove2me | Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyLevelQuotStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyLevelQuotStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:08:05.477448+00:00
-- url     : https://prove2.me/theorems/21b9487b-cc2a-526d-a549-01f7df3c955c
-- title:
--   Nonempty Level Quot Statement
-- statement:
--   Definitions and structural lemmas for Nonempty Level Quot Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NonemptyLevelQuotStatement.lean

import Mathlib
import Definitions.hex_c9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyLevelQuot
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM


