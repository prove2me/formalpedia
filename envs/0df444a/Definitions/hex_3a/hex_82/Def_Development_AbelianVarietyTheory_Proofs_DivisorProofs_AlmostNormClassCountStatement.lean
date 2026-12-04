-- Prove2me | Definitions.hex_3a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCountStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCountStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:33:11.87097+00:00
-- url     : https://prove2.me/theorems/3a82c855-1732-53a6-9957-9d5e70bcf8c6
-- title:
--   Almost Norm Class Count Statement
-- statement:
--   Definitions and structural lemmas for Almost Norm Class Count Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlmostNormClassCountStatement.lean

import Mathlib
import Definitions.hex_15.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCount
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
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


