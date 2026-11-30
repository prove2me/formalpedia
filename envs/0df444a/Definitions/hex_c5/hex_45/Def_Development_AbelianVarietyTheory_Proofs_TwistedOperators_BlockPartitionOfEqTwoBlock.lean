-- Prove2me | Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:56:43.240904+00:00
-- url     : https://prove2.me/theorems/c545ec82-9846-5afe-acef-9742a8941b11
-- title:
--   Block Partition Of Eq Two Block
-- statement:
--   Definitions and structural lemmas for Block Partition Of Eq Two Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockPartitionOfEqTwoBlock.lean

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
namespace GlobalTheory.ParIndex
variable {κ : Type} [CommRing κ] {n r : ℕ}
def parSub (hr : r ≤ n) (H : Subgroup (GL (Fin r) κ)) : Subgroup (GL (Fin n) κ) where
  carrier := {g | g ∈ blockTri (blk2 r) ∧ upperLeftBlock hr g ∈ H}
  one_mem' := ⟨Subgroup.one_mem _, by
    show ext1 (blockTri (blk2 r)) (blkR hr) 1 ∈ H
    rw [blockDiagonalExtendByOnePrimeField_one]; exact Subgroup.one_mem _⟩
  mul_mem' := fun {x y} hx hy => ⟨Subgroup.mul_mem _ hx.1 hy.1, by
    show ext1 (blockTri (blk2 r)) (blkR hr) (x * y) ∈ H
    rw [extendMatrixByIdentityAlongIndices_mul _ hx.1 hy.1]; exact Subgroup.mul_mem _ hx.2 hy.2⟩
  inv_mem' := fun {x} hx => ⟨Subgroup.inv_mem _ hx.1, by
    show ext1 (blockTri (blk2 r)) (blkR hr) x⁻¹ ∈ H
    rw [extendOne_inv _ hx.1]; exact Subgroup.inv_mem _ hx.2⟩
end GlobalTheory.ParIndex
end


