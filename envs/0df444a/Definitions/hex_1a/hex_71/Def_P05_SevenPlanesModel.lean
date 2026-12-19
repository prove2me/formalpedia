-- Prove2me | Definitions.hex_1a.hex_71.Def_P05_SevenPlanesModel
-- name    : P05_SevenPlanesModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:37:16.151196+00:00
-- url     : https://prove2.me/theorems/1a712f02-6f46-5981-8bce-8f03c8c59554
-- title:
--   Seven explicit planes through zero in three binary dimensions
-- statement:
--   Encode vectors of F₂³ by the integers 0 through 7, using bitwise XOR for addition. The seven blocks in index order are [0,2,4,6], [0,1,4,5], [0,3,4,7], [0,1,2,3], [0,2,5,7], [0,1,6,7] and [0,3,5,6]. For two blocks, sumSyndromes lists one XOR per ordered pair of entries, keeping multiplicities.
-- source:
--   Known construction cited in the source README: https://arxiv.org/pdf/1911.13151#page=6. Adapted from A/P05-seven-planes-20261208T131300Z/Proof.lean and README.md. Finite verification only, not a new construction, general classification or one-way function result.

import Std

namespace P05SevenPlanes

def planes : List (List Nat) :=
  [[0,2,4,6], [0,1,4,5], [0,3,4,7], [0,1,2,3],
   [0,2,5,7], [0,1,6,7], [0,3,5,6]]

def plane (i : Fin 7) : List Nat := planes.get i

def sumSyndromes (u v : List Nat) : List Nat :=
  u.flatMap (fun x => v.map (fun y => x ^^^ y))

def Statement : Prop :=
  planes.length = 7 ∧ planes.Nodup ∧
  (∀ u ∈ planes, u.length = 4 ∧ u.Nodup ∧ 0 ∈ u ∧
    (∀ x ∈ u, x < 8) ∧ (∀ x ∈ u, ∀ y ∈ u, (x ^^^ y) ∈ u)) ∧
  (∀ s : Fin 8, s.val ≠ 0 → planes.flatten.count s.val = 3) ∧
  (∀ i j : Fin 7, i ≠ j →
    (∃ x ∈ plane i, x ∉ plane j) ∧
    (sumSyndromes (plane i) (plane j)).length = 16 ∧
    ∀ s : Fin 8, (sumSyndromes (plane i) (plane j)).count s.val = 2)

end P05SevenPlanes


