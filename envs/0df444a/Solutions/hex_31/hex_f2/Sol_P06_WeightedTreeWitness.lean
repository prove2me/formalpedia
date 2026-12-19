-- Prove2me | solution 1 for P06_WeightedTreeWitness
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:05:02.41891+00:00
-- url     : https://prove2.me/submissions/73c7c0a5-946a-4d51-8f00-cbb43dc1fd4d

import Definitions.hex_52.hex_88.Def_P06_WeightedTreeWitnessModel

open P06WeightedWitness

theorem solution (t : Tree) (k : ℕ) : hasWitness t k ↔ k ≤ weight t := by
  induction t generalizing k with
  | leaf w => rfl
  | fork a b ha hb =>
    simp only [hasWitness, weight, ha, hb]
    omega

#print axioms solution
