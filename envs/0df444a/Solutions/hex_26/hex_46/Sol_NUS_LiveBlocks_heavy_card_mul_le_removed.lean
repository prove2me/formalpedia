-- Prove2me | solution 1 for NUS.LiveBlocks.heavy_card_mul_le_removed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:46:06.436642+00:00
-- url     : https://prove2.me/submissions/ee56b973-c8a5-46a1-8acf-9eaf3fd2cd69

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace LiveBlocks
theorem _root_.solution {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (L : ℕ) :
    L * (B.heavy L).card ≤ ∑ v ∈ B.heavy L, (B.block v).card := by
  classical
  calc
    L * (B.heavy L).card = ∑ v ∈ B.heavy L, L := by simp [mul_comm]
    _ ≤ ∑ v ∈ B.heavy L, (B.block v).card := by
      apply Finset.sum_le_sum
      intro v hv
      simpa only [LiveBlocks.heavy, Finset.mem_filter, Finset.mem_univ, true_and]
        using hv
end LiveBlocks
end NUS
