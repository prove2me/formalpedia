-- Prove2me | Definitions.hex_a3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffFieldIdempotentsPeriodSpacesAnyLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffFieldIdempotentsPeriodSpacesAnyLevelStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:55:35.287173+00:00
-- url     : https://prove2.me/theorems/a34a777b-bb65-5d75-b1e1-1da6333e9ea8
-- title:
--   Exists Coeff Field Idempotents Period Spaces Any Level Statement
-- statement:
--   Definitions and structural lemmas for Exists Coeff Field Idempotents Period Spaces Any Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoeffFieldIdempotentsPeriodSpacesAnyLevelStatement.lean

import Mathlib
import Definitions.hex_b1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffFieldIdempotentsPeriodSpacesAnyLevel
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj


