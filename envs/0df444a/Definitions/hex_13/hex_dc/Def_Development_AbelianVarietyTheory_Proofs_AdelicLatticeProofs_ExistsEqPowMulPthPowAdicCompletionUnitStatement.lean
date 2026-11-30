-- Prove2me | Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqPowMulPthPowAdicCompletionUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqPowMulPthPowAdicCompletionUnitStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:54.171659+00:00
-- url     : https://prove2.me/theorems/13dc04a9-66f8-44d1-9690-0be7f21fce34
-- title:
--   Exists Eq Pow Mul Pth Pow Adic Completion Unit Statement
-- statement:
--   Definitions and structural lemmas for Exists Eq Pow Mul Pth Pow Adic Completion Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsEqPowMulPthPowAdicCompletionUnitStatement.lean

import Mathlib
import Definitions.hex_06.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqPowMulPthPowAdicCompletionUnit
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct


