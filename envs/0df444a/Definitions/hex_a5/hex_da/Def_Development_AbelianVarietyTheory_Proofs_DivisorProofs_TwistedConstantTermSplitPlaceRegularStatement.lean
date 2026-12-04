-- Prove2me | Definitions.hex_a5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegularStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:32:44.335383+00:00
-- url     : https://prove2.me/theorems/a5da5f33-7750-5597-bcbb-a5cab16c2a0f
-- title:
--   Twisted Constant Term Split Place Regular Statement
-- statement:
--   Definitions and structural lemmas for Twisted Constant Term Split Place Regular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConstantTermSplitPlaceRegularStatement.lean

import Mathlib
import Definitions.hex_9c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegular
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


