-- Prove2me | solution 2 for Erdos274.Group.ExactCovering.cellEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.10906+00:00
-- url     : https://prove2.me/submissions/0ea53acf-75e4-461a-85d2-1a42beacd43b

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
theorem solution (P : Group.ExactCovering G ι) (i : ι) (h : P.parts i) :
    P.cellEquiv ⟨i, h⟩ = P.reps i * (h : G) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
