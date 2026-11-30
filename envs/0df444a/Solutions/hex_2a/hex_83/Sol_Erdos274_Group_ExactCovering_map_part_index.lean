-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.map_part_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:22.891251+00:00
-- url     : https://prove2.me/submissions/aa1c8f83-4dbe-4d7a-a587-9492b8b43645

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient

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
theorem _root_.solution {Q : Type*} [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (hker : ∀ j, f.ker ≤ P.parts j) (i : ι) :
    ((P.map f hf hker).parts i).index = (P.parts i).index := by
  apply Subgroup.index_map_eq
  · exact hf
  · exact hker i
end Erdos274.Group.ExactCovering
