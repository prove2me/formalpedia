-- Prove2me | solution 2 for ErdosPosa.restr_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:13.712959+00:00
-- url     : https://prove2.me/submissions/91a73e83-d423-4f47-858b-68bd154c6931

module
public import Mathlib
public import Definitions.hex_5d.hex_5c.Def_ErdosPosaLib_EPCyc
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open ErdosPosa
variable {V : Type*}
theorem solution {H : SimpleGraph V} {S : Set V} {a b : V} :
    (restr H S).Adj a b ↔ H.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold restr; try unfold Adj; try unfold H.Adj; first | tauto | simp_all | grind | aesop)
