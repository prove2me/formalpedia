-- Prove2me | solution 1 for Ning2026AFK.thm3_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:41:28.703691+00:00
-- url     : https://prove2.me/submissions/ccfa16e5-a9a4-4827-9772-77d8b8547070

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem thm3_sizes (t : ℕ) :
    ((221 * t : ℤ) - 5 * (44 * t + 1) = t - 5) ∧ ((2356 * t : ℤ) - 5 * (471 * t + 1) = t - 5) ∧
      ((2736 * t : ℤ) - 5 * (547 * t + 1) = t - 5) ∧ (5 * (44 * t + 1) < 221 * t ↔ 6 ≤ t) ∧
      (5 * (471 * t + 1) < 2356 * t ↔ 6 ≤ t) ∧ (5 * (547 * t + 1) < 2736 * t ↔ 6 ≤ t) := by
  refine ⟨by ring, by ring, by ring, by omega, by omega, by omega⟩

end Ning2026AFK

theorem solution (t : ℕ) :
    ((221 * t : ℤ) - 5 * (44 * t + 1) = t - 5) ∧ ((2356 * t : ℤ) - 5 * (471 * t + 1) = t - 5) ∧
      ((2736 * t : ℤ) - 5 * (547 * t + 1) = t - 5) ∧ (5 * (44 * t + 1) < 221 * t ↔ 6 ≤ t) ∧
      (5 * (471 * t + 1) < 2356 * t ↔ 6 ≤ t) ∧ (5 * (547 * t + 1) < 2736 * t ↔ 6 ≤ t) :=
  Ning2026AFK.thm3_sizes t
