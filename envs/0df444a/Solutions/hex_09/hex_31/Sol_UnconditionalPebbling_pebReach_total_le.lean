-- Prove2me | solution 1 for UnconditionalPebbling.pebReach_total_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:59:25.392147+00:00
-- url     : https://prove2.me/submissions/0b47c4ee-2712-4030-b1b6-a3aaf2a8d531

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_ca.hex_d2.Thm_UnconditionalPebbling_pebStep_total_dec

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n} {c c' : Config}
    (hr : PebReach G c c') : total n c' ≤ total n c := by
  induction hr with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih =>
    have hd := pebStep_total_dec hs
    omega
