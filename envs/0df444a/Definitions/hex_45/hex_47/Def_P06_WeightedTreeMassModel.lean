-- Prove2me | Definitions.hex_45.hex_47.Def_P06_WeightedTreeMassModel
-- name    : P06_WeightedTreeMassModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:10:03.75724+00:00
-- url     : https://prove2.me/theorems/45470c99-f9ac-5c78-8ce2-b692e7eaaeff
-- title:
--   Leaf mass of a weighted binary tree
-- statement:
--   Assigns each leaf of natural weight w mass 2^w and adds masses across each binary fork.
-- source:
--   GitLab research/p13-prove2me-formalization, commit 73402ae966a954221d874d8ec833ae472f98c19a, .github/research/formalization/P13/A/workbench/p06-generic-leaf-mass/Code.lean; original event 4d63f7e146b235ddfdea3ac46c0bdfa858877eed. Uses the already-published equivalent weighted-tree recurrence.

import Definitions.hex_52.hex_88.Def_P06_WeightedTreeWitnessModel

namespace P06WeightedMass
open P06WeightedWitness

def leafMass : Tree → ℕ
  | .leaf w => 2 ^ w
  | .fork l r => leafMass l + leafMass r

def Statement : Prop :=
  ∀ t : Tree, 2 ^ weight t ≤ leafMass t ∧
    ∀ k : ℕ, hasWitness t k → 2 ^ k ≤ leafMass t
end P06WeightedMass


