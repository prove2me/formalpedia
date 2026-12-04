-- Prove2me | Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfPolarisedGenericFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfPolarisedGenericFibreStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:29:57.754811+00:00
-- url     : https://prove2.me/theorems/f79c9895-7d68-597f-a20d-9a565c27867d
-- title:
--   Exists Nonzero Section Of Polarised Generic Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Section Of Polarised Generic Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroSectionOfPolarisedGenericFibreStatement.lean

import Mathlib
import Definitions.hex_80.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfPolarisedGenericFibre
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


