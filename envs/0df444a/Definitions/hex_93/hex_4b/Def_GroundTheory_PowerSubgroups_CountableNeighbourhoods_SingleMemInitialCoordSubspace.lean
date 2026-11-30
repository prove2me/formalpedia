-- Prove2me | Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
-- name    : GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:03.603667+00:00
-- url     : https://prove2.me/theorems/934b2e76-f748-4b83-9a67-0081a51a9979
-- title:
--   Single Mem Initial Coord Subspace
-- statement:
--   Definitions and structural lemmas for Single Mem Initial Coord Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/SingleMemInitialCoordSubspace.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Variant₂.N1
def initialCoordSubspace {K : Type*} [Field K] {n : ℕ} (k : ℕ) : Submodule K (Fin n → K) where
  carrier := {v | ∀ i : Fin n, k ≤ (i : ℕ) → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]
end GroundTheory.Variant₂.N1


