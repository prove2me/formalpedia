-- Prove2me | solution 1 for Erdos274.finiteQuotientCover_part_cardinalMk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:31.953824+00:00
-- url     : https://prove2.me/submissions/d9664921-e130-4687-bad5-12369c59f24f

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Theorems.hex_9d.hex_a4.Thm_Erdos274_cardinalMk_eq_map_mul_kernel
public import Theorems.hex_f5.hex_ab.Thm_Erdos274_Group_ExactCovering_commonCore_le_part


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G Q : Type u} [Group G] [Group Q]
variable {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution
    (P : Group.ExactCovering G ι) (i : ι) :
    #(P.parts i) = #(P.finiteQuotientCover.parts i) * #P.commonCore := by
  change #(P.parts i) =
    #((P.parts i).map (QuotientGroup.mk' P.commonCore)) * #P.commonCore
  simpa only [QuotientGroup.ker_mk'] using
    cardinalMk_eq_map_mul_kernel (QuotientGroup.mk' P.commonCore) (P.parts i)
      (by simpa using P.commonCore_le_part i)
end Erdos274
