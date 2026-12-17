-- Prove2me | Definitions.hex_34.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldChartOfInj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldChartOfInj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:56:45.702025+00:00
-- url     : https://prove2.me/theorems/3467efae-b28f-542d-93c5-8dd5481e7c0d
-- title:
--   Field Chart Of Inj
-- statement:
--   Definitions and structural lemmas for Field Chart Of Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FieldChartOfInj.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoClassifyingOfInjectiveFamilyStatement
import Definitions.hex_be.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeFieldPointStatement
import Definitions.hex_c1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionOfMonoOfSmoothOfRelativeDimensionStatement
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenImmersionClassifyingFamilyChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DualOpen
end GlobalTheory.DualOpen


