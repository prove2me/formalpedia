-- Prove2me | Definitions.hex_2e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrixStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrixStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:07.783519+00:00
-- url     : https://prove2.me/theorems/2ecbb240-ad57-5de7-8c5c-b5917222ebfc
-- title:
--   Tendsto Smul Inv Of Mul Tendsto Invertible Matrix Statement
-- statement:
--   Definitions and structural lemmas for Tendsto Smul Inv Of Mul Tendsto Invertible Matrix Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSmulInvOfMulTendstoInvertibleMatrixStatement.lean

import Mathlib
import Definitions.hex_8d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrix
import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology


