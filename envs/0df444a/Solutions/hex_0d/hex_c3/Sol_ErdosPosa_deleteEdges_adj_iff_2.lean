-- Prove2me | solution 2 for ErdosPosa.deleteEdges_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:14.48133+00:00
-- url     : https://prove2.me/submissions/88ca3b15-e31c-4bac-a754-0009cb7cb152

module
public import Mathlib
public import Definitions.hex_5d.hex_5c.Def_ErdosPosaLib_EPCyc
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open ErdosPosa
variable {V : Type*}
theorem solution {G : SimpleGraph V} {u v a b : V} :
    (G.deleteEdges {s(u, v)}).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold G.deleteEdges; try unfold Adj; try unfold G.Adj; first | tauto | simp_all | grind | aesop)
