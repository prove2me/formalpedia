-- Prove2me | Definitions.hex_9a.hex_76.Def_P07_ThirteenBlockCertificateModel
-- name    : P07_ThirteenBlockCertificateModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:27:07.902346+00:00
-- url     : https://prove2.me/theorems/9a76fed2-250d-50b7-a223-15a86f6e2f73
-- title:
--   Thirteen explicit blocks of the four-digit base-four zero fiber
-- statement:
--   The list zeroFiber filters the integers from 0 to 255 by excluding digit 3 in each of four base-four positions. The fixed block lists, Boolean verifier and proposition-level statement specify exact coverage, uniqueness and closure under ternary bitwise XOR.
-- source:
--   Historical P13 workbench B/P07Partition13Witness-20261207T121800Z/Proof.lean, SHA-256 9f2b35e52e469cc050efc15d35f2e8b580ceda410341a866f1b66a59b28211bb. The original finite verifier is supplemented with a proof of the proposition-level partition statement.

import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

namespace P13.P07Partition13Witness

def blocks : List (List Nat) := [[0,1,4,5,16,17,20,21,64,65,68,69,80,81,84,85],[148,149,152,153,164,165,168,169],[72,73,96,97,136,137,160,161],[25,26,41,42,89,90,105,106],[33,34,37,38,129,130,133,134],[82,86,98,102,146,150,162,166],[6,10,36,40,70,74,100,104],[2,8,18,24,128,138,144,154],[9,22],[32,66],[88,101],[132,145],[170]]

def zeroFiber : List Nat :=
  (List.range 256).filter (fun x =>
    (List.range 4).all (fun i => decide (x / 2^(2*i) % 4 ≠ 3)))

def xorClosed (s : List Nat) : Bool :=
  s.all (fun x => s.all (fun y => s.all (fun z =>
    s.contains (Nat.xor (Nat.xor x y) z))))

def witnessOK : Bool :=
  decide (blocks.length = 13) &&
  decide (zeroFiber.length = 81) &&
  decide (blocks.flatten.length = 81) &&
  zeroFiber.all (fun x => decide (blocks.flatten.count x = 1)) &&
  blocks.all (fun s => !s.isEmpty && xorClosed s)

def Closed (s : List Nat) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, Nat.xor (Nat.xor x y) z ∈ s

def Statement : Prop :=
  blocks.length = 13 ∧ zeroFiber.length = 81 ∧ blocks.flatten.length = 81 ∧
  (∀ s ∈ blocks, s ≠ [] ∧ Closed s) ∧
  blocks.flatten.Perm zeroFiber ∧ blocks.flatten.Nodup ∧
  (∀ x : Nat, x ∈ blocks.flatten ↔ x ∈ zeroFiber) ∧
  (∀ x ∈ zeroFiber, blocks.flatten.count x = 1) ∧
  (∀ x ∈ zeroFiber, ∃! i : Fin blocks.length, x ∈ blocks.get i)

end P13.P07Partition13Witness


