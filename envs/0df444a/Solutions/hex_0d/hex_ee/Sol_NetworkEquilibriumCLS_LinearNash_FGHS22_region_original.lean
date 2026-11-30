-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.region_original
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:03:00.627537+00:00
-- url     : https://prove2.me/submissions/f757a1c9-d95d-4b4c-aa5e-0882354c5d3e

import Theorems.hex_5a.hex_57.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_region_candidates
import Theorems.hex_8d.hex_c1.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_preprocess_solution

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (I : AbsInst) (hS1 : I.S 1 ≠ 1) (X Y : ℤ) (h : I.CellInRegion X Y) :
    (I.P (I.S (X / I.K + 1).toNat) ≠ (X / I.K + 1).toNat ∨
      (I.S (I.P (X / I.K + 1).toNat) ≠ (X / I.K + 1).toNat ∧ (X / I.K + 1).toNat ≠ 1)) ∨
    ∃ u : ℕ, (u = ((Y - X / I.K * I.K - I.c - 2) / 4 + 1).toNat ∨
        u = ((X / I.K * I.K + I.K - I.c - 3 - Y) / 4 + 1).toNat) ∧
      (I.C (I.C u) < I.C u ∨ (u < I.C u ∧ I.C (I.C u) = I.C u)) := by
  obtain ⟨hV, hIt⟩ := preprocess_solution I hS1
  rcases region_candidates I X Y h with h1 | h2 | h3
  · exact Or.inl (hV _ h1)
  · exact Or.inr ⟨_, Or.inl rfl, hIt _ h2⟩
  · exact Or.inr ⟨_, Or.inr rfl, hIt _ h3⟩
