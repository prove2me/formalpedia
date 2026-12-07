-- Prove2me | solution 2 for BalanceSpecification.mem_forbiddenShift_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:13.654897+00:00
-- url     : https://prove2.me/submissions/02de0b9b-40f6-462c-b2a8-783e585daf10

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
  exact Iff.rfl
