-- Prove2me | Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeOperatorVectorMemLevelFunctionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeOperatorVectorMemLevelFunctionsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:59:24.810354+00:00
-- url     : https://prove2.me/theorems/c8f2603d-08fc-58d7-a81a-56ab5d5e8149
-- title:
--   Unitary Hecke Operator Vector Mem Level Functions Statement
-- statement:
--   Definitions and structural lemmas for Unitary Hecke Operator Vector Mem Level Functions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeOperatorVectorMemLevelFunctionsStatement.lean

import Mathlib
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeOperatorVectorMemLevelFunctions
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


