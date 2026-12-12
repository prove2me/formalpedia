-- Prove2me | solution 1 for GlobalTheory.LamPairing.finset_fin_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:31:23.939509+00:00
-- url     : https://prove2.me/submissions/bc31c334-5b2c-4e67-8133-13ce2958483b

import Mathlib

theorem solution (I : Finset (Fin 2)) : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
  revert I
  decide
