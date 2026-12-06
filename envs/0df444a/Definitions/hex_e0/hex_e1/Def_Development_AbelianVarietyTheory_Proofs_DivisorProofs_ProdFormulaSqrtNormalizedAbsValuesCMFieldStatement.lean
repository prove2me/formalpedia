-- Prove2me | Definitions.hex_e0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:57:04.839092+00:00
-- url     : https://prove2.me/theorems/e0e1c80a-6f69-5d15-a999-7dce70a38dbb
-- title:
--   Prod Formula Sqrt Normalized Abs Values CMField Statement
-- statement:
--   Definitions and structural lemmas for Prod Formula Sqrt Normalized Abs Values CMField Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement.lean

import Mathlib
import Definitions.hex_d7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMField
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


