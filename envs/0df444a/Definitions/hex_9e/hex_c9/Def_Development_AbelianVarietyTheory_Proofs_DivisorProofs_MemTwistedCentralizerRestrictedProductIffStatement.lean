-- Prove2me | Definitions.hex_9e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerRestrictedProductIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerRestrictedProductIffStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:45:35.34903+00:00
-- url     : https://prove2.me/theorems/9ec98ef3-efc5-57bf-84be-aee616ddfb1d
-- title:
--   Mem Twisted Centralizer Restricted Product Iff Statement
-- statement:
--   Definitions and structural lemmas for Mem Twisted Centralizer Restricted Product Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTwistedCentralizerRestrictedProductIffStatement.lean

import Mathlib
import Definitions.hex_e1.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerRestrictedProductIff
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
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


