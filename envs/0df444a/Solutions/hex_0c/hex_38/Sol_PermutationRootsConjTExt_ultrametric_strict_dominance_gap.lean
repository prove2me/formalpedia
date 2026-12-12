-- Prove2me | solution 1 for PermutationRootsConjTExt.ultrametric_strict_dominance_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:13:16.085025+00:00
-- url     : https://prove2.me/submissions/24967784-3e8d-4e86-be92-0906cec89fe9

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution
    (v M j fM fPrev fj dM : Nat)
    (hstep : fM = fPrev + dM)
    (hmono : fj ≤ fPrev)
    (hj : j + 1 ≤ M) :
    (v + 1) * M + fM ≥ ((v + 1) * j + fj) + (v + 1) + dM := by
  have hmul : (v + 1) * (j + 1) ≤ (v + 1) * M := Nat.mul_le_mul_left (v + 1) hj
  have hdist : (v + 1) * (j + 1) = (v + 1) * j + (v + 1) := Nat.mul_succ (v + 1) j
  omega
