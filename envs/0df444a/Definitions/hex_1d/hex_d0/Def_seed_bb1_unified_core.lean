-- Prove2me | Definitions.hex_1d.hex_d0.Def_seed_bb1_unified_core
-- name    : seed_bb1_unified_core
-- status  : Definition
-- author  : @Kdu0309
-- created : 2026-12-10T03:05:35.541275+00:00
-- url     : https://prove2.me/theorems/1dd01c6c-f866-51b0-97f6-9adc425d991b
-- title:
--   BB(1) unified SAT and arithmetic query definitions
-- statement:
--   Unified query datatype, recursive Boolean SAT key, shared machine and counter-machine encodings, CNF syntax and evaluation. No open assertion is included.
-- source:
--   https://github.com/kdurepo/seed/blob/b7c30fd8fd7948f01b27d2e29fb3ad03964191c6/research/BB1Unified.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core

namespace SeedBB1SAT

def Key : (n : Nat) → ((Fin n → Bool) → Bool) → Bool
  | 0, F => F Fin.elim0
  | n+1, F =>
    Key n (fun a => F (Fin.cases false a)) ||
    Key n (fun a => F (Fin.cases true a))

def machine (n : Nat) (F : (Fin n → Bool) → Bool) : SeedBB1.Machine :=
  SeedBB1.encode (!(Key n F))

def fullLeaves : Nat → Nat
  | 0 => 1
  | n+1 => fullLeaves n + fullLeaves n

def falseCalls : Nat → Nat := fullLeaves

end SeedBB1SAT

namespace SeedBB1Unified

inductive Query where
  | sat (n : Nat) (F : (Fin n → Bool) → Bool)
  | goldbach (n : Nat)
  | legendre (n : Nat)
  | twin (p : Nat)
  | sieve (p : Nat)
  | collatz (n t : Nat)

def Key : Query → Bool
  | .sat n F => SeedBB1SAT.Key n F
  | .goldbach n => SeedGoldbachBB.pairExists n
  | .legendre n => SeedBB1Progress.legendreBit n
  | .twin p => SeedBB1Encoding.twinBit p
  | .sieve p => SeedBB1Encoding.candidateBit p
  | .collatz n t => SeedBB1Encoding.collatzBit n t

def Meaning : Query → Prop
  | .sat n F => ∃ a : Fin n → Bool, F a = true
  | .goldbach n => ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q
  | .legendre n => ∃ p ∈ Set.Ioo (n^2) ((n+1)^2), Nat.Prime p
  | .twin p => Nat.Prime p ∧ Nat.Prime (p+2)
  | .sieve p => Nat.Prime p ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2
  | .collatz n t => (SeedBB1Progress.step^[t]) n = 1

def machine (q : Query) : SeedBB1.Machine := SeedBB1.encode (Key q)

def Halts (q : Query) : Prop :=
  ∃ t : Nat, (SeedBB1.run (machine q) t).halted = true

def counterMachine (q : Query) : SeedBB1.Machine := SeedBB1.encode (!(Key q))

abbrev CNF (n : Nat) := List (List (Fin n × Bool))

def evalCNF {n : Nat} (F : CNF n) (a : Fin n → Bool) : Bool :=
  F.all (fun clause => clause.any (fun lit => a lit.1 == lit.2))

end SeedBB1Unified


