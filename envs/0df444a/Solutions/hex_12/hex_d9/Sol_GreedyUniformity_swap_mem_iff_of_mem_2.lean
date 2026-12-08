-- Prove2me | solution 2 for GreedyUniformity.swap_mem_iff_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:59.426215+00:00
-- url     : https://prove2.me/submissions/f807b93b-a4fd-4999-8c86-5c6a59d80afb

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
theorem solution
    {R : Finset V} {a b x : V} (ha : a ∈ R) (hb : b ∈ R) :
    Equiv.swap a b x ∈ R ↔ x ∈ R := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Equiv.swap; first | tauto | simp_all | grind | aesop)
