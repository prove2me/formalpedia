-- Prove2me | Definitions.hex_68.hex_f6.Def_FbddLow_BinaryOps
-- name    : FbddLow_BinaryOps
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T00:55:38.302488+00:00
-- url     : https://prove2.me/theorems/68f6c231-724f-54d7-ac23-51e152f3677e
-- title:
--   Bit-stream arithmetic with explicit trace counters
-- statement:
--   Little-endian Boolean lists encode natural numbers by $\operatorname{value}([])=0$ and $\operatorname{value}(b::t)=[b]+2\operatorname{value}(t)$. This module defines digit addition, comparison, subtraction with borrow, one-step reduction, residue operations and repeated-doubling operations on such streams. Their accompanying natural-number counters are explicit model traces, not verified wall-clock time or a standard-machine simulation.
-- source:
--   Original P10 low-degree sparse-FBDD formalization using the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_d2.hex_e1.Def_FbddLow_BitResidue
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

@[expose] public section

namespace FbddLow.BinaryOps

/-- A Boolean digit interpreted as a natural number. -/
def bitValue (b : Bool) : ℕ := if b then 1 else 0

/-- Little-endian binary digits; leading zero digits are allowed. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => bitValue b + 2 * value bs

def sumBit (a b carry : Bool) : Bool := (a != b) != carry

def carryBit (a b carry : Bool) : Bool :=
  (a && b) || (a && carry) || (b && carry)









/-- Fixed-width streaming addition. Each recursive step consumes one bit
from each input (padding with false) and emits one output bit. The second
component counts a conservative fixed number of local Boolean/list actions;
it is not a claim about the Lean evaluator's wall-clock runtime. -/
def addTrace : ℕ → List Bool → List Bool → Bool → List Bool × ℕ
  | 0, _, _, carry => (if carry then [true] else [], 1)
  | n + 1, xs, ys, carry =>
      let a := xs.headD false
      let b := ys.headD false
      let rest := addTrace n xs.tail ys.tail (carryBit a b carry)
      (sumBit a b carry :: rest.1, rest.2 + 8)













structure CompareTrace where
  lt : Bool
  eq : Bool
  cost : ℕ

/-- Streaming comparison from the most significant recursive suffix back to
the least significant digit. The two result bits report strict order and
equality separately. -/
def compareTrace : ℕ → List Bool → List Bool → CompareTrace
  | 0, _, _ => ⟨false, true, 1⟩
  | n + 1, xs, ys =>
      let a := xs.headD false
      let b := ys.headD false
      let rest := compareTrace n xs.tail ys.tail
      ⟨rest.lt || (rest.eq && !a && b), rest.eq && (a == b), rest.cost + 8⟩











def borrowBit (a b borrow : Bool) : Bool :=
  (!a && b) || (!a && borrow) || (b && borrow)



structure SubTrace where
  bits : List Bool
  borrow : Bool
  cost : ℕ

/-- Fixed-width bit-stream subtraction, with an explicit final borrow. -/
def subTrace : ℕ → List Bool → List Bool → Bool → SubTrace
  | 0, _, _, borrow => ⟨[], borrow, 1⟩
  | n + 1, xs, ys, borrow =>
      let a := xs.headD false
      let b := ys.headD false
      let rest := subTrace n xs.tail ys.tail (borrowBit a b borrow)
      ⟨sumBit a b borrow :: rest.bits, rest.borrow, rest.cost + 8⟩















/-- Conditional subtraction performed on the actual input bit streams.
The output may contain high-order zero digits. The trace also charges the
traversals needed to measure both input lists. -/
def reduceBitsTrace (p x : List Bool) : List Bool × ℕ :=
  let n := max x.length p.length
  let cmp := compareTrace n x p
  if cmp.lt then (x, cmp.cost + 1)
  else
    let q := subTrace n x p false
    (q.bits, cmp.cost + q.cost + 1)







/-- Add two residue bit streams and perform the same one-subtraction reduction
used by `addResidue`. -/
def addResidueBitsTrace (p a b : List Bool) : List Bool × ℕ :=
  let n := max a.length b.length
  let sum := addTrace n a b false
  let reduced := reduceBitsTrace p sum.1
  (reduced.1, sum.2 + reduced.2 + 1)







/-- Compute `(a + p - b)` on bit streams before the same one-subtraction
reduction used by `subResidue`. -/
def subResidueBitsTrace (p a b : List Bool) : List Bool × ℕ :=
  let n := max a.length p.length
  let sum := addTrace n a p false
  let m := max sum.1.length b.length
  let difference := subTrace m sum.1 b false
  let reduced := reduceBitsTrace p difference.bits
  (reduced.1, sum.2 + difference.cost + reduced.2 + 1)







/-- Compute `2^i mod p` by shared doubling on binary streams. No huge
intermediate `2^i` is constructed. -/
def powTwoBitsTrace (p : List Bool) : ℕ → List Bool × ℕ
  | 0 => reduceBitsTrace p [true]
  | i + 1 =>
      let previous := powTwoBitsTrace p i
      let doubled := addResidueBitsTrace p previous.1 previous.1
      (doubled.1, previous.2 + doubled.2 + 1)







/-- The table shift `r - 2^i (mod p)` executed entirely on bit streams. -/
def shiftBitsTrace (p r : List Bool) (i : ℕ) : List Bool × ℕ :=
  let power := powTwoBitsTrace p i
  let shifted := subResidueBitsTrace p r power.1
  (shifted.1, power.2 + shifted.2 + 1)











































end FbddLow.BinaryOps


