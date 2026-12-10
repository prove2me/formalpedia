-- Prove2me | solution 1 for Dangalchev2026.thm3
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T11:21:26.783353+00:00
-- url     : https://prove2.me/submissions/6afb73ef-a5a9-490f-bfed-143d356914dc

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_6b.hex_c1.Thm_Dangalchev2026_thm2
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) :
    closeness (compPrism (⊤ : SimpleGraph (Fin n))) = (9 * (n : ℚ) ^ 2 - n) / 8 := by
  have h1 : ∀ u : Fin n, n2 (⊤ : SimpleGraph (Fin n)) u = 0 := fun u => by
    simp [n2, edist_top, ite_eq_iff]
  have h2 : ∀ u : Fin n, n2 (⊥ : SimpleGraph (Fin n)) u = 0 := fun u => by
    simp [n2, edist_bot, ite_eq_iff]
  simp [thm2, h1, h2]
