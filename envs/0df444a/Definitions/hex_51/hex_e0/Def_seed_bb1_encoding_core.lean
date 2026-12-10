-- Prove2me | Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
-- name    : seed_bb1_encoding_core
-- status  : Definition
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:15.718689+00:00
-- url     : https://prove2.me/theorems/51e0c287-8c4f-50b1-bd66-8fd9976df2a3
-- title:
--   BB(1) conjecture encoding definitions
-- statement:
--   Machine encodings for finite prime-pair tests, prime-interval tests, twin-prime candidate counts, and bounded Collatz runs. No open assertions are included.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core

namespace SeedBB1Encoding

def Stops (b : Bool) : Prop :=
  ∃ t : Nat, (SeedBB1.run (SeedBB1.encode b) t).halted = true

def goldMachine (n : Nat) : SeedBB1.Machine :=
  SeedBB1.encode (!SeedGoldbachBB.pairExists n)

def legendreMachine (n : Nat) : SeedBB1.Machine :=
  SeedBB1.encode (!SeedBB1Progress.legendreBit n)

def twinBit (p : Nat) : Bool := decide (Nat.Prime p ∧ Nat.Prime (p+2))

def candidateBit (p : Nat) : Bool :=
  decide (Nat.Prime p ∧ ∀ d : Fin (p+3),
    2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2)

def machineCount (b : Nat → Bool) (X : Nat) : Nat :=
  ((Finset.range X).filter (fun p =>
    (SeedBB1.run (SeedBB1.encode (b p)) 1).halted = true)).card

def collatzBit (n t : Nat) : Bool :=
  decide ((SeedBB1Progress.step^[t]) n = 1)

end SeedBB1Encoding


