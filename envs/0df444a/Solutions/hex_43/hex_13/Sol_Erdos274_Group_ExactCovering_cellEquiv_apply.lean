-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.cellEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:53.78041+00:00
-- url     : https://prove2.me/submissions/411eb39f-f077-409e-bb17-4479f14b0191

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
open Erdos274.Group Erdos274.Group.ExactCovering
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
namespace Erdos274.Group.ExactCovering
theorem _root_.solution (P : Group.ExactCovering G ι) (i : ι) (h : P.parts i) :
    P.cellEquiv ⟨i, h⟩ = P.reps i * (h : G) :=
  rfl
end Erdos274.Group.ExactCovering
