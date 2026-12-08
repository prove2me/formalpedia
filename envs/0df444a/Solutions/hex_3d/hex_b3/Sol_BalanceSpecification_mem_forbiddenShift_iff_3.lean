-- Prove2me | solution 3 for BalanceSpecification.mem_forbiddenShift_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:18.918581+00:00
-- url     : https://prove2.me/submissions/7ef9e7e1-770e-4387-878c-09c705acdd8e

module
public import Definitions.hex_2c.hex_74.Def_BalanceSpecificaton_LanguageProperties
public import Mathlib.Tactic
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
set_option autoImplicit true
@[expose] public section
public section
open BalanceSpecification
variable {A : Type*}
variable [TopologicalSpace A] [DiscreteTopology A]
theorem solution {F : Set (Word A)} {x : Configuration A} :
    x ∈ (forbiddenShift F).carrier ↔ ∀ w ∈ F, ∀ k : ℤ, block x k w.length ≠ w := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold block; try unfold w.length; first | tauto | simp_all | grind | aesop)
