-- Prove2me | Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
-- name    : seed_bb1_progress_core
-- status  : Definition
-- author  : @Kdu0309
-- created : 2026-12-10T02:07:42.49912+00:00
-- url     : https://prove2.me/theorems/ffcd6741-a850-59df-a03d-50cd2635e6c7
-- title:
--   BB(1) finite-checker definitions
-- statement:
--   Machine commands, configurations, blank-tape runs, finite prime-pair and prime-interval checkers, and finite sieve counts. This module defines the objects used in the verified Seed BB(1) lemmas; it contains no open assertions.
-- source:
--   https://github.com/kdurepo/seed/blob/291e112ef32cf95f7c91ed8dbd777ab54d24b385/research/BB1Progress.lean

import Mathlib

namespace SeedBB1

structure Command where
  write : Bool
  right : Bool
  stop : Bool
  deriving DecidableEq, Repr

structure Machine where
  onZero : Command
  onOne : Command
  deriving DecidableEq, Repr

structure Config where
  head : Int
  tape : Int → Bool
  halted : Bool

def initial : Config := ⟨0, fun _ => false, false⟩

def step (M : Machine) (c : Config) : Config :=
  if c.halted then c else
    let a := if c.tape c.head then M.onOne else M.onZero
    ⟨c.head + (if a.right then 1 else -1),
      fun i => if i = c.head then a.write else c.tape i, a.stop⟩

def run (M : Machine) : Nat → Config
  | 0 => initial
  | k+1 => step M (run M k)

def ahead (M : Machine) (c : Config) : Prop :=
  c.halted = false ∧
  ∀ i : Int, (if M.onZero.right then c.head ≤ i else i ≤ c.head) →
    c.tape i = false

def accepts (M : Machine) : Bool := M.onZero.stop

def encode (b : Bool) : Machine :=
  ⟨⟨true, true, b⟩, ⟨true, true, false⟩⟩

def FirstHaltsAt (M : Machine) (k : Nat) : Prop :=
  (run M k).halted = true ∧
    ∀ j : Nat, j < k → (run M j).halted = false

end SeedBB1

namespace SeedGoldbachBB

def pairExists (n : Nat) : Bool :=
  decide (∃ p : Fin (n + 1), ∃ q : Fin (n + 1),
    Nat.Prime p.val ∧ Nat.Prime q.val ∧ n = p.val + q.val)

def machine (k : Nat) : SeedBB1.Machine :=
  SeedBB1.encode (!pairExists (2 * k + 4))

def haltedBy (k : Nat) : Bool :=
  decide (∃ i : Fin (k + 1), SeedBB1.accepts (machine i.val) = true)

end SeedGoldbachBB

namespace SeedBB1Progress

def step (n : Nat) : Nat := if Even n then n/2 else 3*n+1

def legendreBit (n : Nat) : Bool :=
  decide (∃ p : Fin ((n+1)^2), n^2 < p.val ∧ Nat.Prime p.val)

def candidateCount (X : Nat) : Nat :=
  ((Finset.range X).filter (fun p =>
      decide (Nat.Prime p ∧ ∀ d : Fin (p+3),
        2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)).card

def twinCount (X : Nat) : Nat :=
  ((Finset.range X).filter (fun p =>
      decide (Nat.Prime p ∧ Nat.Prime (p+2)) = true)).card

end SeedBB1Progress


