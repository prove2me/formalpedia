-- Prove2me | Definitions.hex_0a.hex_e2.Def_E488_Main
-- name    : E488_Main
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:28.891839+00:00
-- url     : https://prove2.me/theorems/0ae2f7c5-e42d-5539-aa90-48348d5135f1
-- title:
--   Definitions from Main: Statement
-- statement:
--   Definitions used in the formal proof of Erdos Problem 488: `Statement`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Main.lean

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic

open Finset

open scoped Classical

namespace Erdos488

/-- Erdős Problem 488, exactly as `erdos_488` in formal-conjectures. -/
def Statement : Prop := ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ᵉ (n : ℕ) (m > n), A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n

end Erdos488


