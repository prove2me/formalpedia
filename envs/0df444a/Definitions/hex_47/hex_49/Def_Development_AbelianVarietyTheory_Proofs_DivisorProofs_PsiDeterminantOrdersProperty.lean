-- Prove2me | Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantOrdersProperty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantOrdersProperty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:36:22.914395+00:00
-- url     : https://prove2.me/theorems/4749a0be-6bee-54db-9b21-c5978f10b02e
-- title:
--   Psi Determinant Orders Property
-- statement:
--   Definitions and structural lemmas for Psi Determinant Orders Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiDeterminantOrdersProperty.lean

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeLatticeElementPropertyStatement
import Definitions.hex_e9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiPropertyStatement
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatible
import Definitions.hex_ef.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfLeadOrdersEq
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfTwistedEq
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


