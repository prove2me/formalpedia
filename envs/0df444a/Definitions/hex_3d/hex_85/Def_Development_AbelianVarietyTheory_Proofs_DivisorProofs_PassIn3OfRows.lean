-- Prove2me | Definitions.hex_3d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PassIn3OfRows
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PassIn3OfRows
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:15:00.608139+00:00
-- url     : https://prove2.me/theorems/3d85061f-e165-53f1-aa93-ce3d8a89384b
-- title:
--   Pass In3 Of Rows
-- statement:
--   Definitions and structural lemmas for Pass In3 Of Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PassIn3OfRows.lean

import Mathlib
import Definitions.hex_b6.hex_bf.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitivePackageFullHecke
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_16.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFamilyGivenCharactersMultiplicityOneStatement
import Definitions.hex_18.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCharacterPlacewiseCuspidalParabolicProductStatement
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityLinearCharacterEqCharacterSumStatement
import Definitions.hex_e3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatMuPOfRowTest
import Definitions.hex_31.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspIndProdCharOfIsProdCuspChar
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReordEqConj
import Definitions.hex_47.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesCardAndResidueLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Cx NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


