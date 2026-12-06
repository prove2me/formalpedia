-- Prove2me | Definitions.hex_5b.hex_6e.Def_SscRingInverse
-- name    : SscRingInverse
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:50.336644+00:00
-- url     : https://prove2.me/theorems/5b6e66de-0375-5704-afea-868babfcbf10
-- title:
--   Inverses in a binary polynomial extension
-- statement:
--   Use binary coefficient words as initial values for Newton inversion and check the lifted candidates by dense array equality.

import Definitions.hex_7c.hex_21.Def_SscRingCode

namespace Ssc.D1.RingCode

/-- Binary coefficient words with the constant coefficient first. -/
def bitWords : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 =>
    let tails := bitWords n
    tails.map (Fin.cons false) ++ tails.map (Fin.cons true)

/-- Polish a tentative inverse with Newton's formula y ← y (2 − xy). -/
def refineInverse {X : Type} (ops : RingCode X) (one x : X) (rounds : ℕ) (y : X) : X :=
  Nat.rec y (fun _ z => ops.mul z (ops.sub (ops.add one one) (ops.mul x z))) rounds

def bitVector {p n : ℕ} (word : Fin n → Bool) : Vector (ZMod (2^p)) n :=
  Vector.ofFn (fun i => if word i then 1 else 0)

def scalarOne {p d : ℕ} : Vector (ZMod (2^p)) (d+1) :=
  Vector.ofFn (fun i => if i=0 then 1 else 0)

/-- Every possible inverse modulo two is tried once. At full precision the candidate
is checked by exact array equality. Only the positive-degree inner extension is searched. -/
def inverse {p d : ℕ} (low x : Vector (ZMod (2^p)) (d+1)) : Option (Vector (ZMod (2^p)) (d+1)) :=
  let ops := (residues p).quotient low
  let one := scalarOne
  ((bitWords (d+1)).map (fun word => refineInverse ops one x p (bitVector word))).find?
    (fun candidate => decide (ops.mul x candidate=one))

end Ssc.D1.RingCode


