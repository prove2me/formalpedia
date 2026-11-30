-- Prove2me | Definitions.hex_28.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantValuationBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantValuationBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:43.433511+00:00
-- url     : https://prove2.me/theorems/283e809f-b279-56ff-9e83-14f5b56cbb29
-- title:
--   Psi Determinant Valuation Bound
-- statement:
--   Definitions and structural lemmas for Psi Determinant Valuation Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiDeterminantValuationBound.lean

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_bf.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantEigenPropertyStatement
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantElementProductStatement
import Definitions.hex_54.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionOnMonoidLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


