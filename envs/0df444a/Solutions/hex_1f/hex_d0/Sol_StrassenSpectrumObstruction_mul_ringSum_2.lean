-- Prove2me | solution 2 for StrassenSpectrumObstruction.mul_ringSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:44:31.303882+00:00
-- url     : https://prove2.me/submissions/101ee79a-2422-4964-a4a1-9cdb6b25e8b9

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) (c : K) :
    ∀ (n : Nat) (f : Fin n → K),
      R.mul c (ringSum R n f) = ringSum R n (fun i => R.mul c (f i))
  | 0, _ => by
      simp only [ringSum]
      rw [R.mul_comm, R.zero_mul]
  | k + 1, f => by
      simp only [ringSum]
      rw [R.left_distrib, solution R c k]
