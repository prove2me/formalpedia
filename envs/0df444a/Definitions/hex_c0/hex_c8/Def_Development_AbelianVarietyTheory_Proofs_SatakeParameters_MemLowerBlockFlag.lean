-- Prove2me | Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLowerBlockFlag
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLowerBlockFlag
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:38:40.735488+00:00
-- url     : https://prove2.me/theorems/c0c877b4-6e09-5aa1-ac2a-0341c769f8be
-- title:
--   Mem Lower Block Flag
-- statement:
--   Definitions and structural lemmas for Mem Lower Block Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemLowerBlockFlag.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.LowerBlockFlag
def f0 {k : Type} [Field k] {a s : ℕ} {d : Fin s → ℕ} (e : (i : Fin s) × Fin (d i) ≃ Fin a) (c : Fin s) :
    Submodule k (Fin a → k) where
  carrier := {v | ∀ p : Fin a, c < GlobalTheory.SmGL.blk e p → v p = 0}
  add_mem' {u v} hu hv p hp := by
    rw [Pi.add_apply, hu p hp, hv p hp, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r {v} hv p hp := by
    rw [Pi.smul_apply, hv p hp, smul_zero]
end GlobalTheory.LowerBlockFlag


