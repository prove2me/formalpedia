-- Prove2me | Definitions.hex_f3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongOfSmoothInj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongOfSmoothInj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:39:34.102845+00:00
-- url     : https://prove2.me/theorems/f3b7ab32-c21a-52ec-8caf-5540ae97d9ed
-- title:
--   Lifts Along Of Smooth Inj
-- statement:
--   Definitions and structural lemmas for Lifts Along Of Smooth Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsAlongOfSmoothInj.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_7f.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlong
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_34.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldChartOfInj
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSpectrumDualNumber
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongSmallExtensionOfDualNumberLiftingStatement
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongPrincipalSmallExtensionStatement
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


