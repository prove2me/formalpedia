-- Prove2me | Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMulSimpleUIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMulSimpleUIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:23:28.477238+00:00
-- url     : https://prove2.me/theorems/b8075b35-7808-54dd-8c52-70689c455fce
-- title:
--   Cell Mul Simple UIntegral
-- statement:
--   Definitions and structural lemmas for Cell Mul Simple UIntegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.WeylCell Formalism.UG
namespace GlobalTheory.GKFactor.UnitaryInt
open GlobalTheory.GKFactor
variable {L : Type} [Field L] {n : ℕ}
local notation "M" x:max => ((x : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
section Comb
variable {n : ℕ}
end Comb
section Hyps
variable {n : ℕ}
end Hyps
end GlobalTheory.GKFactor.UnitaryInt


