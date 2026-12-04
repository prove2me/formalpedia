-- Prove2me | Definitions.hex_65.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroOnClosedFibreCompleteLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroOnClosedFibreCompleteLocalStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:29:45.335588+00:00
-- url     : https://prove2.me/theorems/65111932-e161-51a7-8f49-a1bfb3bd660f
-- title:
--   Exists Section Nonzero On Closed Fibre Complete Local Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Nonzero On Closed Fibre Complete Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionNonzeroOnClosedFibreCompleteLocalStatement.lean

import Mathlib
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroOnClosedFibreCompleteLocal
import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_df.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegExp
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.LN


