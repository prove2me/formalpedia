-- Prove2me | Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffFieldIdempotentCuttingPeriodSpaces
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffFieldIdempotentCuttingPeriodSpaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T17:06:43.392146+00:00
-- url     : https://prove2.me/theorems/935376d4-8387-59d5-831f-d7ddca77cf70
-- title:
--   Exists Coeff Field Idempotent Cutting Period Spaces
-- statement:
--   Definitions and structural lemmas for Exists Coeff Field Idempotent Cutting Period Spaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoeffFieldIdempotentCuttingPeriodSpaces.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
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
noncomputable section
namespace GlobalTheory.CompRat
open GlobalTheory.CompIdem ReciprocityTheory.ChartRestriction.G.TB.ValAt
end GlobalTheory.CompRat


