-- Prove2me | Definitions.hex_b7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerLocalUnitaryCommOfSeparableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerLocalUnitaryCommOfSeparableStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:49.921938+00:00
-- url     : https://prove2.me/theorems/b7018d74-ac73-5e6d-91f2-1231da06dcf4
-- title:
--   Twisted Centralizer Local Unitary Comm Of Separable Statement
-- statement:
--   Definitions and structural lemmas for Twisted Centralizer Local Unitary Comm Of Separable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerLocalUnitaryCommOfSeparableStatement.lean

import Mathlib
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerLocalUnitaryCommOfSeparable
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


