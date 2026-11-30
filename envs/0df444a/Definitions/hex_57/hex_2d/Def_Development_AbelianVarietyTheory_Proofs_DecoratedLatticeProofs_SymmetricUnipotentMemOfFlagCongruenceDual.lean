-- Prove2me | Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagCongruenceDual
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagCongruenceDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:25.673872+00:00
-- url     : https://prove2.me/theorems/572d50fc-9ad1-5f26-a666-ee56f9413d3d
-- title:
--   Symmetric Unipotent Mem Of Flag Congruence Dual
-- statement:
--   Definitions and structural lemmas for Symmetric Unipotent Mem Of Flag Congruence Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricUnipotentMemOfFlagCongruenceDual.lean

import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
namespace GlobalTheory.FlagCase
theorem dualIdx_lt' {ρ k a : ℕ} (h : a < 2 * ρ + k + 1) : dualIdx ρ k a < 2 * ρ + k + 1 := by
  unfold dualIdx; split_ifs <;> omega
end GlobalTheory.FlagCase


