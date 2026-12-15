-- Prove2me | solution 1 for Erdos881.not_statement_of_private_targets
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:31:29.432722+00:00
-- url     : https://prove2.me/submissions/5da02d9d-bf25-47f8-98bf-f92c8f617387

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic
import Theorems.hex_c5.hex_a3.Thm_Erdos881_private_target_criterion

open Filter
open Erdos881
theorem solution
    (h : ∃ (k : ℕ) (A : Set ℕ), IsAsymptoticAddBasisOfOrder A k ∧
      ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    ¬ Statement := by
  obtain ⟨k, A, hA, hpriv⟩ := h
  intro hS
  obtain ⟨hmin, hno⟩ := private_target_criterion hA hpriv
  exact hno (hS k A hmin)
