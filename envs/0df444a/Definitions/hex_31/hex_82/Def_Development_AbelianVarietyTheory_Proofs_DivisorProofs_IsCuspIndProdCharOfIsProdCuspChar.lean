-- Prove2me | Definitions.hex_31.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspIndProdCharOfIsProdCuspChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspIndProdCharOfIsProdCuspChar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:41:33.6689+00:00
-- url     : https://prove2.me/theorems/31829eae-8d09-5574-a424-1170dedb0e53
-- title:
--   Is Cusp Ind Prod Char Of Is Prod Cusp Char
-- statement:
--   Definitions and structural lemmas for Is Cusp Ind Prod Char Of Is Prod Cusp Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspIndProdCharOfIsProdCuspChar.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_0a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneWhittakerVectorDimHolds
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RealOneVector
end GlobalTheory.RealOneVector


