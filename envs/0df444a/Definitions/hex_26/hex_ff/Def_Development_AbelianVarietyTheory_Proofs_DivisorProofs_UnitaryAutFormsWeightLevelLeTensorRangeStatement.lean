-- Prove2me | Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelLeTensorRangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelLeTensorRangeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:47:55.384993+00:00
-- url     : https://prove2.me/theorems/26ff5bf5-c0fc-51ea-a446-b6a04e5b7b6a
-- title:
--   Unitary Aut Forms Weight Level Le Tensor Range Statement
-- statement:
--   Definitions and structural lemmas for Unitary Aut Forms Weight Level Le Tensor Range Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAutFormsWeightLevelLeTensorRangeStatement.lean

import Mathlib
import Definitions.hex_d9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelLeTensorRange
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


