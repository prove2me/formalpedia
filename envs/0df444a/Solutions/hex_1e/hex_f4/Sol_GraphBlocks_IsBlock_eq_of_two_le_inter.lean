-- Prove2me | solution 1 for GraphBlocks.IsBlock.eq_of_two_le_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:05:25.099952+00:00
-- url     : https://prove2.me/submissions/0f995da3-a1d4-4273-b323-143b529b943d

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_c5.hex_d8.Thm_GraphBlocks_IsNonseparable_union

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
namespace IsBlock
theorem _root_.solution [Finite V] {B B' : Set V} (hB : IsBlock G B)
    (hB' : IsBlock G B') (h2 : 2 ≤ (B ∩ B').ncard) : B = B' := by
  have hU := hB.1.union hB'.1 h2
  exact (hB.2 _ Set.subset_union_left hU).symm.trans (hB'.2 _ Set.subset_union_right hU)
end IsBlock
end GraphBlocks
