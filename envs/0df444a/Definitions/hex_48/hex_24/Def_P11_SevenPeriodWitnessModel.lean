-- Prove2me | Definitions.hex_48.hex_24.Def_P11_SevenPeriodWitnessModel
-- name    : P11_SevenPeriodWitnessModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:11:55.78667+00:00
-- url     : https://prove2.me/theorems/4824104a-e0d4-5358-ab7d-182b10606f79
-- title:
--   Two concrete integer triples and their seven residue signatures
-- statement:
--   Defines A = [1,1256,1581], B = [311,636,1891], the seven moduli [1,3,7,15,31,63,127], the minimum-middle-maximum residue signature, insertion-sorted residue lists, and the joint witness statement.
-- source:
--   P11 K=7 integer witness, SevenExtensionsWitness.witnessDistinctSumAndSpan and SevenExtensionsWitness.periodSignatures, with an explicit check against insertion-sorted residue lists.

import Lean
namespace SevenExtensionsWitness

def A : List Nat := [1, 1256, 1581]
def B : List Nat := [311, 636, 1891]

def signature (m : Nat) (xs : List Nat) : List Nat :=
  match xs.map (fun x => x % m) with
  | [a,b,c] =>
    let lo := Nat.min a (Nat.min b c)
    let hi := Nat.max a (Nat.max b c)
    [lo, a+b+c-lo-hi, hi]
  | _ => []

def periods : List Nat := [1, 3, 7, 15, 31, 63, 127]

def insertResidue (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertResidue x ys

def sortedResidues (m : Nat) (xs : List Nat) : List Nat :=
  (xs.map (fun x => x % m)).foldr insertResidue []

def Statement : Prop :=
  (A ++ B).Nodup ∧ A.sum = B.sum ∧
  1*1256 + 1*1581 + 1256*1581 = 311*636 + 311*1891 + 636*1891 ∧
  (A ++ B).foldl Nat.min 1891 = 1 ∧ (A ++ B).foldl Nat.max 0 = 1891 ∧
  ∀ m ∈ periods, signature m A = signature m B ∧
    signature m A = sortedResidues m A ∧ signature m B = sortedResidues m B ∧
    sortedResidues m A = sortedResidues m B

end SevenExtensionsWitness


