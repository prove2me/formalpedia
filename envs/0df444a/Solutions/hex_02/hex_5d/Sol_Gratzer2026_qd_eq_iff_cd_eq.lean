-- Prove2me | solution 1 for Gratzer2026.qd_eq_iff_cd_eq
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T12:59:24.403331+00:00
-- url     : https://prove2.me/submissions/137fd05b-fb50-431e-9a0c-d5e2b951adb3

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Theorems.hex_5e.hex_5d.Thm_Gratzer2026_qd_eq_cd_sq
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

open Gratzer2026 in
theorem solution (α β : Type*) [Lattice α] [Lattice β] : qd α = qd β ↔ cd α = cd β := by
  rw [qd_eq_cd_sq, qd_eq_cd_sq]
  exact pow_left_inj₀ (by unfold cd; positivity) (by unfold cd; positivity) two_ne_zero
