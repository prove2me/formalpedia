-- Prove2me | solution 1 for Dangalchev2026.thm13_n4_printed_value_wrong
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T11:21:30.903356+00:00
-- url     : https://prove2.me/submissions/82e86408-062d-4a74-8f3c-c93b44e8ce07

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_2d.hex_b7.Thm_Dangalchev2026_c4_values
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

open Dangalchev2026 SimpleGraph in
theorem solution :
    residual (compPrism (cycleGraph 4)) ≠ ((133 / 8 : ℚ) : WithTop ℚ) := by
  rw [c4_values.2.1, Ne, WithTop.coe_inj]
  norm_num
