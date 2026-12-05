-- Prove2me | Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRationalPointsConjInSupportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRationalPointsConjInSupportStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T23:23:58.864953+00:00
-- url     : https://prove2.me/theorems/69114027-8b2a-52e2-be3a-e5db250f167b
-- title:
--   Finite Rational Points Conj In Support Statement
-- statement:
--   Definitions and structural lemmas for Finite Rational Points Conj In Support Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRationalPointsConjInSupportStatement.lean

import Mathlib
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRationalPointsConjInSupport
import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


