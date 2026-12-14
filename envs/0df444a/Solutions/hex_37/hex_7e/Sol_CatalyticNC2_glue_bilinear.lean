-- Prove2me | solution 1 for CatalyticNC2.glue_bilinear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:05:52.139478+00:00
-- url     : https://prove2.me/submissions/599180cb-5a16-46c7-a23b-c9853f657217

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
open CatalyticNC2

theorem solution {w W : ℕ} (A B : Finset (Fin w))
    (P P' Q Q' : Table w W) :
    glue A B (P + P') Q = glue A B P Q + glue A B P' Q ∧
      glue A B P (Q + Q') = glue A B P Q + glue A B P Q' := by
  constructor <;>
  · funext s
    simp only [glue, sumOver, Pi.add_apply, add_mul, mul_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
