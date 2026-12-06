-- Prove2me | Definitions.hex_d6.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralLiftCoprimeDerivativeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralLiftCoprimeDerivativeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:08.097067+00:00
-- url     : https://prove2.me/theorems/d6175480-60c1-5c9f-9aee-a418a6a7f01a
-- title:
--   Eventually Integral Lift Coprime Derivative Statement
-- statement:
--   Definitions and structural lemmas for Eventually Integral Lift Coprime Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralLiftCoprimeDerivativeStatement.lean

import Mathlib
import Definitions.hex_7e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralLiftCoprimeDerivative
import Mathlib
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


