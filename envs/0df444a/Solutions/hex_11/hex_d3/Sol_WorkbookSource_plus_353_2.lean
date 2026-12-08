-- Prove2me | solution 2 for WorkbookSource.plus_353
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:03.006691+00:00
-- url     : https://prove2.me/submissions/3150b6ba-c097-459a-9e88-6c5d7b5cd47c

import Mathlib
open Real Nat
theorem solution (X Y : Prop) : X → Y ↔ ¬(X ∧ ¬Y) := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
