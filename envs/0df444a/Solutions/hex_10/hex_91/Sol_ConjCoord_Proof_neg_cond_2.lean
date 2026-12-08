-- Prove2me | solution 2 for ConjCoord.Proof.neg_cond
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:17.056037+00:00
-- url     : https://prove2.me/submissions/733ef14b-01d2-461e-8c17-18aaf434e43f

module
public import Definitions.hex_c7.hex_42.Def_ConjCoord_Reps
public import Definitions.hex_fa.hex_1c.Def_ConjCoord_TwoSquares
set_option autoImplicit true
@[expose] public section
public section
open Finset
open ConjCoord ConjCoord.Proof
theorem solution (β : ℤ) : ((-β) % 16 = 6 ∨ (-β) % 16 = 10) ↔ (β % 16 = 6 ∨ β % 16 = 10) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
