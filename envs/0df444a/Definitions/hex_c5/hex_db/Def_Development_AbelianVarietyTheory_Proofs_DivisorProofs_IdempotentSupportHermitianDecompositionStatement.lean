-- Prove2me | Definitions.hex_c5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSupportHermitianDecompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSupportHermitianDecompositionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:16:52.371379+00:00
-- url     : https://prove2.me/theorems/c5dbcbdc-a997-5ec3-9df3-a92f4c66ee4d
-- title:
--   Idempotent Support Hermitian Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Idempotent Support Hermitian Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentSupportHermitianDecompositionStatement.lean

import Mathlib
import Definitions.hex_83.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSupportHermitianDecomposition
import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar


