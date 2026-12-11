-- Prove2me | solution 1 for Ilic2026.Gsk_other_indices
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:39:38.604903+00:00
-- url     : https://prove2.me/submissions/6058c8fb-5e21-44e1-be8c-b9067ccf1b14

import Theorems.hex_5c.hex_15.Thm_Ilic2026_index_chain
import Theorems.hex_53.hex_1a.Thm_Ilic2026_Gsk_randic_lt
import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph Ilic2026

theorem solution (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) :
    Ilic2026.harmonic (Gsk s k) < 7 * (s * k : ℝ) / 4 ∧
      Ilic2026.modRandic (Gsk s k) < 7 * (s * k : ℝ) / 4 := by
  have h1 : Ilic2026.randic (Gsk s k) < 7 * (s * k : ℝ) / 4 := Ilic2026.Gsk_randic_lt s k hs hk h
  obtain ⟨h2, h3, -⟩ := Ilic2026.index_chain (Gsk s k)
  exact ⟨lt_of_le_of_lt h3 h1, lt_of_le_of_lt (h2.trans h3) h1⟩
