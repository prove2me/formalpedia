-- Prove2me | solution 1 for Gratzer2026.main_le
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:53:27.161376+00:00
-- url     : https://prove2.me/submissions/439d3a22-2abf-42ff-8c9e-d47a0e80ac60

import Theorems.hex_16.hex_57.Thm_Gratzer2026_part1_bound
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

theorem solution {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) : cd L ≤ cd S := by
  refine le_trans ?_ (part1_bound S hS)
  exact le_mul_of_one_le_right (by unfold cd; positivity) (one_le_pow₀ (by norm_num))
