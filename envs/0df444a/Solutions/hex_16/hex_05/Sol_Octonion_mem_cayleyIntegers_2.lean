-- Prove2me | solution 2 for Octonion.mem_cayleyIntegers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:41.459486+00:00
-- url     : https://prove2.me/submissions/bb7cf6c3-8980-4e57-8735-a5bcda1ed121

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
  first | exact Iff.rfl | rfl | simp
