-- Prove2me | Definitions.hex_00.hex_75.Def_P11_TwelvePeriodWitnessModel
-- name    : P11_TwelvePeriodWitnessModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:22:22.499763+00:00
-- url     : https://prove2.me/theorems/00753894-b13d-5a65-927e-5222205cf2a2
-- title:
--   Two concrete triples, their power sums and twelve residue lists
-- statement:
--   Defines the triples [0,2605320,4178181] and [1040130,1045506,4697865], the span 4697865, the moduli 2^j - 1 for j = 1 through 12, power sums, insertion-sorted residue lists and the joint witness statement.
-- source:
--   P11 K=12 explicit witness, P11K12.different, equalMoments, sameResidues and spanExact, with an explicit check of the full modulus list.

import Lean
namespace P11K12

def left : List Nat := [0, 2605320, 4178181]
def right : List Nat := [1040130, 1045506, 4697865]
def span : Nat := 4697865
def moduli : List Nat := (List.range 12).map (fun j => 2^(j+1)-1)
def moment (k : Nat) (xs : List Nat) : Nat := (xs.map (· ^ k)).sum

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (sortNat xs)

def residues (m : Nat) (xs : List Nat) : List Nat :=
  sortNat (xs.map (· % m))

def Statement : Prop :=
  (left ++ right).Nodup ∧
  (moment 1 left = moment 1 right ∧ moment 2 left = moment 2 right) ∧
  moduli.all (fun m => decide (residues m left = residues m right)) = true ∧
  ((left ++ right).min? = some 0 ∧ (left ++ right).max? = some span) ∧
  moduli = [1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095]

end P11K12


