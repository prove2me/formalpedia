-- Prove2me | solution 2 for DeletionCode.CircleUniform.measurableSet_smallArc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.172811+00:00
-- url     : https://prove2.me/submissions/b4c6611d-debe-44fa-a668-4f34af02669c

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_50.hex_9a.Def_DeletionCode_CircleUniform
set_option autoImplicit true
open DeletionCode DeletionCode.CircleUniform
open MeasureTheory Set
open scoped ENNReal
theorem solution (Q : ℕ) : MeasurableSet (smallArc Q) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold smallArc; first | fun_prop | continuity | measurability | simp_all | aesop)
