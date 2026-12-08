-- Prove2me | Definitions.hex_c0.hex_59.Def_Prove2MeTwoLonelyRunnerInsertions
-- name    : Prove2MeTwoLonelyRunnerInsertions
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:39.197672+00:00
-- url     : https://prove2.me/theorems/c0597e66-56ec-5885-8152-c54aa98e8dcb
-- title:
--   Two unrestricted positive integer speed insertions on a short time interval — definitions
-- statement:
--   The distance uses the smaller of the fractional part and its distance to one. The base speed r=i+1 is multiplied by mᵢ. The gcd condition ranges over the interval from p−r through mᵢ(p−r)−1.
-- source:
--   Goddyn and Wong, Tight instances of the lonely runner, simultaneous acceleration family, https://zenodo.org/records/8275490

import Mathlib

namespace Prove2MeTwoLonelyRunnerInsertions

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

noncomputable def delay (p : ℕ) : ℝ := 1/((p : ℝ)+2)

noncomputable def window (p : ℕ) : Set ℝ := Set.Icc (delay p) (1/(p : ℝ))

def ValidAcceleration (p : ℕ) (m : Fin (p-1) → ℕ) : Prop :=
  ∀ i, let r := i.val+1
       let s := p-r
       0 < m i ∧ ∀ k : ℕ, s ≤ k → k < m i * s → 1 < Nat.gcd r k

end Prove2MeTwoLonelyRunnerInsertions


