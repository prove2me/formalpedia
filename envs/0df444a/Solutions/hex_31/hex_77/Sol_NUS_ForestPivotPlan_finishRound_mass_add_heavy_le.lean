-- Prove2me | solution 1 for NUS.ForestPivotPlan.finishRound_mass_add_heavy_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:03.991605+00:00
-- url     : https://prove2.me/submissions/527d5b90-0bdb-4932-bcf3-859f73c5da7e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_46.Thm_NUS_LiveBlocks_heavy_card_mul_le_removed
import Theorems.hex_6b.hex_c0.Thm_NUS_LiveBlocks_mass_promote_add_removed
import Theorems.hex_a5.hex_5a.Thm_NUS_ForestPivotPlan_contractedBlocks_mass_le

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) (L : ℕ) :
    (plan.finishRound L).blocks.mass +
        L * (plan.contract.blocks.heavy L).card ≤ st.blocks.mass := by
  have hremoved := plan.contract.blocks.heavy_card_mul_le_removed L
  have hsplit := plan.contract.blocks.mass_promote_add_removed
    (plan.contract.blocks.heavy L)
  have hcontract := plan.contractedBlocks_mass_le
  calc
    (plan.finishRound L).blocks.mass +
        L * (plan.contract.blocks.heavy L).card ≤
      (plan.finishRound L).blocks.mass +
        ∑ v ∈ plan.contract.blocks.heavy L,
          (plan.contract.blocks.block v).card := Nat.add_le_add_left hremoved _
    _ = plan.contract.blocks.mass := hsplit
    _ ≤ st.blocks.mass := hcontract
end NUS.ForestPivotPlan
