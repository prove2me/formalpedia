-- Prove2me | Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionDistribHaarCharEqAbsHalfSqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionDistribHaarCharEqAbsHalfSqStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:16.080196+00:00
-- url     : https://prove2.me/theorems/e3cbeec9-cff1-5128-84fb-e33ded9c15e2
-- title:
--   Adic Completion Distrib Haar Char Eq Abs Half Sq Statement
-- statement:
--   Definitions and structural lemmas for Adic Completion Distrib Haar Char Eq Abs Half Sq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionDistribHaarCharEqAbsHalfSqStatement.lean

import Mathlib
import Definitions.hex_16.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionDistribHaarCharEqAbsHalfSq
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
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


