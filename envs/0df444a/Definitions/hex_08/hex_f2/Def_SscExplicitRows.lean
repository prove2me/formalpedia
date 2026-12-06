-- Prove2me | Definitions.hex_08.hex_f2.Def_SscExplicitRows
-- name    : SscExplicitRows
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:57.642556+00:00
-- url     : https://prove2.me/theorems/08f219d3-7124-5b1f-97b7-ea87709f9860
-- title:
--   Finite-ring computation of crossing row coefficients
-- statement:
--   Compute signed odd parts of slot offsets and evaluate the crossing coefficients by Newton inversion and ring powering, removing the prescribed power of two before modular reduction.

import Definitions.hex_5b.hex_6e.Def_SscRingInverse
import Definitions.hex_b1.hex_0d.Def_SscRecursion

namespace Ssc.D1

/-- Search only the valuations allowed at the current grouping bit. The offset may be
negative. The returned quotient is computed by signed Euclidean division. -/
def oddOrder (i : ℕ) (h : ℤ) : ℕ :=
  ((List.range (i+1)).find? (fun v =>
    let d := h / 2^v
    decide (h=2^v*d ∧ d%2=1))).getD 0

namespace RingCode

def power {X : Type} (ops : RingCode X) (one x : X) : ℕ → X
  | 0 => one
  | n+1 => ops.mul (power ops one x n) x

/-- Remove the known factor 2^(b+1) from the formula before reducing at finite precision.
The denominator is odd modulo two, so the binary word one is already a Newton seed. -/
def crossingQuotient {X : Type} (ops : RingCode X) (integer : ℤ → X) (p a i v : ℕ)
    (d : ℤ) (z diagonal : X) (b : ℕ) : X :=
  let one := integer 1
  let α := power ops one (integer 2) (a-v)
  let β := power ops one (integer 2) (i-v)
  let D := ops.add (integer d) (ops.mul (integer 2) (ops.mul α z))
  let U := refineInverse ops one D p one
  ops.mul (ops.mul (ops.mul (ops.mul α z) diagonal) U) (power ops one (ops.mul β U) b)

end RingCode

/-- The finite-ring table for every row and tile of a packed call. Only the diagonal grid
weight, evaluated once at the current sample, is supplied externally. -/
def TileLayout.explicitTable {X K : Type} [DecidableEq K] {n a r : ℕ} (L : TileLayout K n a r)
    (ops : RingCode X) (integer : ℤ → X) (shift : Grid a) (p : ℕ) (z diagonal : X)
    (e : Fin n) (t : L.Addresses) (b : ℕ) : X :=
  if (L.place e).1=t.1 ∧ L.rowSide e=(L.endpoints t).1 ∧ L.rowSide e≠(L.endpoints t).2 then
    let h := centeredGridRep (packetCenter a) shift-(t.2.val:ℤ)+(L.place e).2.val
    let v := oddOrder L.coord.val h
    ops.crossingQuotient integer p a L.coord.val v (h / 2^v) z diagonal b
  else ops.zero

end Ssc.D1


