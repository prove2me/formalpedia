-- Prove2me | Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfSumPlusMinusRepsEqZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfSumPlusMinusRepsEqZeroStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:17.80583+00:00
-- url     : https://prove2.me/theorems/a11d8a68-2be5-5121-b72b-1a4dd148cb03
-- title:
--   Coeff Eq Zero Of Sum Plus Minus Reps Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Coeff Eq Zero Of Sum Plus Minus Reps Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffEqZeroOfSumPlusMinusRepsEqZeroStatement.lean

import Mathlib
import Definitions.hex_34.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfSumPlusMinusRepsEqZero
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


