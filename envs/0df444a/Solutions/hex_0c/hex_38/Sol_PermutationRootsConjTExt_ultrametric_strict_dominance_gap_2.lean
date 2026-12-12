-- Prove2me | solution 2 for PermutationRootsConjTExt.ultrametric_strict_dominance_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:13:18.007771+00:00
-- url     : https://prove2.me/submissions/75aca205-1960-40e3-853d-000f0b378364

import Mathlib
import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution
    (v M j fM fPrev fj dM : Nat)
    (hstep : fM = fPrev + dM)
    (hmono : fj ≤ fPrev)
    (hj : j + 1 ≤ M) :
    (v + 1) * M + fM ≥ ((v + 1) * j + fj) + (v + 1) + dM := by
  subst hstep
  have : (v+1)*(j+1) ≤ (v+1)*M := Nat.mul_le_mul_left _ hj
  nlinarith
