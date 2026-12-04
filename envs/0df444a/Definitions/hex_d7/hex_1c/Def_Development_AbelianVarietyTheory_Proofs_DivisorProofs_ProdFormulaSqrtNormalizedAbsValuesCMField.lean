-- Prove2me | Definitions.hex_d7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMField
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:06:50.189994+00:00
-- url     : https://prove2.me/theorems/d71ce2f6-fc5e-5a05-8262-dfc42847a1f6
-- title:
--   Prod Formula Sqrt Normalized Abs Values CMField
-- statement:
--   Definitions and structural lemmas for Prod Formula Sqrt Normalized Abs Values CMField, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFormulaSqrtNormalizedAbsValuesCMField.lean

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.ProdForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.ProdForm


