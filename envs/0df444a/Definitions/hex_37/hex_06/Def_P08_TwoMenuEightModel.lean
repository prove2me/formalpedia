-- Prove2me | Definitions.hex_37.hex_06.Def_P08_TwoMenuEightModel
-- name    : P08_TwoMenuEightModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:49:13.410135+00:00
-- url     : https://prove2.me/theorems/37063f30-ab3a-57e4-8f2e-fa608443c4d7
-- title:
--   Two explicit three-bit label lists on eight indices
-- statement:
--   The left list is [1,1,2,2,4,7,5,6] and the right list is [4,7,5,6,1,1,2,2], both indexed by Fin 8. A triple of values is accepted when each is nonzero, all are pairwise distinct, and their three-way bitwise XOR is nonzero.
-- source:
--   P08 two-menu eight-label construction. The original increasing-triple certificate follows from the statement for all ordered triples with pairwise distinct indices.

import Std

namespace P13B.TwoMenuEight

def left : Fin 8 → Nat := [1,1,2,2,4,7,5,6].get
def right : Fin 8 → Nat := [4,7,5,6,1,1,2,2].get

def good (a b c : Nat) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  Nat.xor (Nat.xor a b) c ≠ 0

instance (a b c : Nat) : Decidable (good a b c) := by
  unfold good
  infer_instance

def Statement : Prop :=
  (∀ i : Fin 8, 0 < left i ∧ left i < 8 ∧ 0 < right i ∧ right i < 8) ∧
  (∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k →
    good (left i) (left j) (left k) ∨ good (right i) (right j) (right k))

end P13B.TwoMenuEight


