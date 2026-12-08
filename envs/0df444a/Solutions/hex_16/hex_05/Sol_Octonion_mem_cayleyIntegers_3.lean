-- Prove2me | solution 3 for Octonion.mem_cayleyIntegers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:03:25.542529+00:00
-- url     : https://prove2.me/submissions/0868fad7-5bcc-408e-8272-60cb7712dbe5

import Definitions.hex_71.hex_0d.Def_Octonion_cayleyIntegers
import Definitions.hex_60.hex_ae.Def_Octonion_octonions
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open Quaternion Octonion BigOperators
theorem solution (x : octonions ℚ) :
    x ∈ cayleyIntegers ↔ isCayley x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold cayleyIntegers; try unfold isCayley; first | tauto | simp_all | grind | aesop)
