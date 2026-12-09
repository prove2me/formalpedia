-- Prove2me | solution 1 for TwoPathSNFCycleSquare.thm4_cycle_square_mod12_exact_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:30:25.385003+00:00
-- url     : https://prove2.me/submissions/1b886ccb-2fd8-4f09-a133-c82922085e42

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem solution :
    (∀ n : Nat, (n % 3 = 0 ∧ n % 4 = 1) ↔ n % 12 = 9) ∧
    (∀ t : Nat,
      (1 + 2 * ((12 * t + 1 - 1) / 4 - (((12 * t + 1) / 3) + 1) / 2) = 2 * t + 1) ∧
      (1 + 2 * ((12 * t + 5 - 1) / 4 - (((12 * t + 5) / 3) + 1) / 2) = 2 * t + 1) ∧
      (1 + 2 * ((12 * t + 9 - 1) / 4 - (((12 * t + 9) / 3) + 1) / 2) = 2 * t + 1)) := by
  constructor
  · intro n
    constructor
    · intro ⟨h3, h4⟩; omega
    · intro h9; exact ⟨by omega, by omega⟩
  · intro t; refine ⟨by omega, by omega, by omega⟩
