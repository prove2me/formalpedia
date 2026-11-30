-- Prove2me | Definitions.hex_8e.hex_30.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitBallSubring
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitBallSubring
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:55:25.317739+00:00
-- url     : https://prove2.me/theorems/8e3026f4-6754-4383-89ea-b7394e899e46
-- title:
--   Unit Ball Subring
-- statement:
--   Definitions and structural lemmas for Unit Ball Subring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnitBallSubring.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
def unitBallSubring (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha


