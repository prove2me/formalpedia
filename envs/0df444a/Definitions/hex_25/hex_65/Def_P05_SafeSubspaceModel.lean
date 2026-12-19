-- Prove2me | Definitions.hex_25.hex_65.Def_P05_SafeSubspaceModel
-- name    : P05_SafeSubspaceModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T03:49:49.744233+00:00
-- url     : https://prove2.me/theorems/25654a0e-a520-5054-8254-56164be58f0e
-- title:
--   Three-bit safe vectors, even-plane closure, and six-bit dual masks
-- statement:
--   safe v excludes v = 1, 2, 4; even3 selects the even three-bit plane {0,3,5,6}; dualCheck tests the three parity equations v0 xor v1, v2 xor v3, v4 xor v5; dualCanon v = min v (v xor 63). The Statement records finite closure for safe vectors and the canonical six-bit dual checks.
-- source:
--   P13 workbench A/P05-safe-subspace-20261208T174300Z/Proof.lean and README.md; original P05 event P05-20261208T172900Z. Finite Boolean checks only; subspace counting, the joint eight-context circuit sweep, and any cryptographic existence statement are not formalized.

import Std

namespace P05SafeSubspace

def safe (v : Nat) : Bool := v != 1 && v != 2 && v != 4

def even3 (v : Nat) : Bool := v == 0 || v == 3 || v == 5 || v == 6

def dualCheck (v : Nat) : Bool :=
  Bool.xor (v.testBit 0) (v.testBit 1) &&
  Bool.xor (v.testBit 2) (v.testBit 3) &&
  Bool.xor (v.testBit 4) (v.testBit 5)

def dualCanon (v : Nat) : Nat := min v (v ^^^ 63)

def Statement : Prop :=
  (∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
    safe a.val = true → safe b.val = true → safe (a.val ^^^ b.val) = true →
    even3 a.val = true ∧ even3 b.val = true ∧ even3 (a.val ^^^ b.val) = true) ∧
  (∀ v : Fin 64, dualCheck v.val = true →
    dualCanon v.val = 21 ∨ dualCanon v.val = 22 ∨
    dualCanon v.val = 25 ∨ dualCanon v.val = 26) ∧
  (dualCheck 21 = true ∧ dualCheck 22 = true ∧
    dualCheck 25 = true ∧ dualCheck 26 = true)

end P05SafeSubspace


