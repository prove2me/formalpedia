-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.map_leftCosets_pairwiseDisjoint_iff_ker_le_commonCore
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:13.504781+00:00
-- url     : https://prove2.me/submissions/7c466559-9aa9-42b9-ba09-dcad2a0dd033

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Theorems.hex_1c.hex_cc.Thm_Erdos274_Group_ExactCovering_map_leftCosets_pairwiseDisjoint_iff_ker_le
public import Theorems.hex_f5.hex_ab.Thm_Erdos274_Group_ExactCovering_commonCore_le_part


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
variable (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution
    {Q : Type*} [Group Q] (f : G →* Q) :
    (Set.univ : Set ι).PairwiseDisjoint (fun j ↦
      f (P.reps j) • ((P.parts j).map f : Set Q)) ↔
      f.ker ≤ P.commonCore := by
  rw [P.map_leftCosets_pairwiseDisjoint_iff_ker_le]
  constructor
  · intro hparts
    apply Subgroup.normal_le_normalCore.mpr
    exact le_iInf hparts
  · intro hcore j
    exact hcore.trans (P.commonCore_le_part j)
end Erdos274.Group.ExactCovering
