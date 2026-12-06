-- Prove2me | Definitions.hex_32.hex_33.Def_SscSampleStream
-- name    : SscSampleStream
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:27.157513+00:00
-- url     : https://prove2.me/theorems/32337715-90a3-5fdd-9e5d-088035fc4459
-- title:
--   Accumulate recursive contraction samples
-- statement:
--   Multiply returned child blocks and add each weighted product to the running sample in the finite tower ring.

import Definitions.hex_99.hex_ab.Def_SscStreamWeight
import Definitions.hex_34.hex_41.Def_SscCrossingMachine
import Definitions.hex_15.hex_fe.Def_SscArrayTree

namespace Ssc.D1.SampleStream

open WordCode WordCode.WordFunction

def seed (w : List Bool) (p ell : ℕ) (digits : List Bool) (count : ℕ) :=
  CrossingMachine.embedded w p ell ((2:ℤ)^(GlobalModeTape.sumCost digits count p))

def zero (w : List Bool) (p ell : ℕ) := CrossingMachine.embedded w p ell 0

def multiply (w : List Bool) (p ell : ℕ) (acc x : List Bool) := TowerFunction.applyWord .mul w p ell acc x

def add (w : List Bool) (p ell : ℕ) (acc x : List Bool) := TowerFunction.applyWord .add w p ell acc x

variable {n} {w x y xs : Store n→List Bool} {p ell c : Store n→ℕ}

noncomputable def start (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell)
    (X : Routine xs) (C : Number c) : Routine (fun s=>seed (w s) (p s) (ell s) (xs s) (c s)) := by
  let j := BinaryInt.ofNat (OrderMachine.power sound (GlobalModeTape.weight X C P))
  apply (CrossingMachine.intWord sound W P E j).convert
  intro s; simp only [seed,CrossingMachine.embedded,Nat.cast_pow,Nat.cast_ofNat]

noncomputable def empty (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell) :
    Routine (fun s=>zero (w s) (p s) (ell s)) := CrossingMachine.intWord sound W P E (BinaryInt.constInt 0)

def factor (W : Routine w) (P : Number p) (E : Number ell) (A : Routine x) (X : Routine y) :
    Routine (fun s=>multiply (w s) (p s) (ell s) (x s) (y s)) := TowerFunction.call .mul W P E A X

def collect (W : Routine w) (P : Number p) (E : Number ell) (A : Routine x) (X : Routine y) :
    Routine (fun s=>add (w s) (p s) (ell s) (x s) (y s)) := TowerFunction.call .add W P E A X

/-- A specification of the tape contents after each requested child has returned.
Only the running product survives a group iteration. -/
def term (w : List Bool) (p ell : ℕ) (xs : List ℕ) (child : Fin 64→List Bool) :=
  (List.finRange 64).foldl (fun acc g=>multiply w p ell acc (child g)) (seed w p ell (ModeCursorTape.nums xs) xs.length)

/-- Contents of the sample accumulator after the depth-first mode cursor is exhausted. -/
def value (w : List Bool) (p ell count : ℕ) (child : List ℕ→Fin 64→List Bool) :=
  (exponentLists (GlobalModeTape.tiers count p) (p-1)).foldl
    (fun acc xs=>add w p ell acc (term w p ell xs (child xs))) (zero w p ell)

end Ssc.D1.SampleStream


