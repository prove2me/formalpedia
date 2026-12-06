-- Prove2me | Definitions.hex_f6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfEqualGramTraceFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfEqualGramTraceFormsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:56:55.897512+00:00
-- url     : https://prove2.me/theorems/f6c61a7c-2d66-514b-a8fc-1ea9d55a6fd0
-- title:
--   Exists Norm Of Equal Gram Trace Forms Statement
-- statement:
--   Definitions and structural lemmas for Exists Norm Of Equal Gram Trace Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormOfEqualGramTraceFormsStatement.lean

import Mathlib
import Definitions.hex_0a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfEqualGramTraceForms
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfSeparable
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_6a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntidiagTwistedNorm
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


