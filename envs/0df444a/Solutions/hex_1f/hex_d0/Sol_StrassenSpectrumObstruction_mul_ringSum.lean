-- Prove2me | solution 1 for StrassenSpectrumObstruction.mul_ringSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:44:05.901661+00:00
-- url     : https://prove2.me/submissions/1f29f7bb-746e-4558-ba07-99979c80f8a4

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) (c : K) :
    ∀ (n : Nat) (f : Fin n → K),
      R.mul c (ringSum R n f) = ringSum R n (fun i => R.mul c (f i)) := by
  intro n
  induction n with
  | zero => intro f; simp only [ringSum]; rw [R.mul_comm]; exact R.zero_mul c
  | succ k ih =>
    intro f
    simp only [ringSum]
    rw [R.left_distrib, ih]
