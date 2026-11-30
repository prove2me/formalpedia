-- Prove2me | solution 1 for Erdos274.natCard_eq_iff_cardinalMk_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:25.026714+00:00
-- url     : https://prove2.me/submissions/9e6583f2-ee62-4e75-b9da-e60493ba24ae

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {α β : Type u}
namespace Erdos274
theorem _root_.solution [Finite α] [Finite β] :
    Nat.card α = Nat.card β ↔ #α = #β := by
  rw [← Nat.cast_card, ← Nat.cast_card, Nat.cast_inj]
end Erdos274
