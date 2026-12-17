-- Prove2me | Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
-- name    : CarbonPricingTraffic_Computation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:29:45.0515+00:00
-- url     : https://prove2.me/theorems/09ca2469-7eb3-51b6-a2f0-07bc2aa2011a
-- title:
--   Rational inputs, binary encodings and machine models for Theorems 5.1–5.3
-- statement:
--   A **rational network** is a Section 5 network whose demands, breakpoints, coefficients $a,b$ and charges $g$ are rationals; it is cast to a real network. Inputs and outputs are bit strings: naturals in binary (self-delimiting), integers with a sign bit, rationals as reduced numerator and positive denominator, tables in row-major order; a budget $B$ is appended where needed. Outputs: a rational (`encRat`), a rational commodity–edge flow, a list of rational knots with rational flows, an interval $[lo,hi]$ or $[lo,\infty)$.
--
--   "Computed exactly in finite time" is Mathlib's `Computable` for a map on bit strings; "polynomial time" (`PolyTimeBits`) is a Mathlib `TM2` Turing machine computing the map on every input within a polynomial in the input length.
--
--   **Formalization Note** The input length is the usual binary encoding length, so polynomial time is bit complexity, as in the paper's use of [36] and Cramer/Hadamard bounds.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorems 5.1–5.3, pp. 27, 32, 35

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-!
# The computation model of Theorems 5.1–5.3: rational inputs, binary encodings, machines

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2, Theorems 5.1 (p. 27), 5.2 (p. 32) and 5.3 (p. 35): "for rational input data,
… can be computed exactly in finite time", "can be found in polynomial time".

**Formalization Note.**
* `RatNetwork` is a Section 5 network whose numerical data (demands, breakpoints, coefficients
  `a, b`, charges `g`) are rationals; `toPANetwork` casts them to reals.
* Inputs and outputs are bit strings. Naturals are written in binary in a self-delimiting field
  (every payload bit is preceded by `1`, a `0` ends the field), integers add a sign bit, rationals
  are (numerator, positive denominator) in lowest terms. So input length is the usual binary
  encoding length of the instance.
* A network is encoded as `nV, nE, nI, K`, then the tables `tail, head, src, snk, dem, bp, slope,
  offset, ext` in row-major order. A budget/credit amount `B` is appended for Theorems 5.2 and 5.3.
* "Computed exactly in finite time" is `Computable` (Mathlib's partial recursive functions) of a
  map on bit strings; "polynomial time" is `PolyTimeBits`: one Mathlib `TM2` Turing machine
  (`Turing.TM2ComputableInPolyTime`, the identity encoding of bit strings over the alphabet
  `Bool`) computes the map on every input in time polynomial in the input length.
-/

open scoped BigOperators

/-- A self-delimiting field: every payload bit is preceded by `true`; `false` ends the field. -/
def bitField (bits : List Bool) : List Bool := bits.flatMap (fun b => [true, b]) ++ [false]

/-- Binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool := bitField n.bits

/-- Binary encoding of an integer: a sign bit and the binary absolute value. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- Binary encoding of a rational: reduced numerator and positive denominator. -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

/-- Concatenated encodings of a finite table. -/
def encTable {n : ℕ} {α : Type} (enc : α → List Bool) (f : Fin n → α) : List Bool :=
  (List.ofFn fun k => enc (f k)).flatten

/-- A Section 5 network with rational data. -/
structure RatNetwork where
  nV : ℕ
  nE : ℕ
  nI : ℕ
  K : ℕ
  tail : Fin nE → Fin nV
  head : Fin nE → Fin nV
  src : Fin nI → Fin nV
  snk : Fin nI → Fin nV
  dem : Fin nI → ℚ
  bp : Fin nE → Fin K → ℚ
  slope : Fin nE → Fin (K + 1) → ℚ
  offset : Fin nE → Fin (K + 1) → ℚ
  ext : Fin nE → ℚ

namespace RatNetwork

variable (D : RatNetwork)

/-- The real network with the same (rational) data. -/
def toPANetwork : PANetwork where
  nV := D.nV
  nE := D.nE
  nI := D.nI
  K := D.K
  tail := D.tail
  head := D.head
  src := D.src
  snk := D.snk
  dem := fun i => (D.dem i : ℝ)
  bp := fun e k => (D.bp e k : ℝ)
  slope := fun e k => (D.slope e k : ℝ)
  offset := fun e k => (D.offset e k : ℝ)
  ext := fun e => (D.ext e : ℝ)

/-- The binary encoding of a rational network. -/
def encode : List Bool :=
  encNat D.nV ++ encNat D.nE ++ encNat D.nI ++ encNat D.K ++
  encTable (fun v : Fin D.nV => encNat v) D.tail ++
  encTable (fun v : Fin D.nV => encNat v) D.head ++
  encTable (fun v : Fin D.nV => encNat v) D.src ++
  encTable (fun v : Fin D.nV => encNat v) D.snk ++
  encTable encRat D.dem ++
  encTable (fun row => encTable encRat row) D.bp ++
  encTable (fun row => encTable encRat row) D.slope ++
  encTable (fun row => encTable encRat row) D.offset ++
  encTable encRat D.ext

/-- The encoding of a rational network together with a rational budget (credit amount) `B`. -/
def encodeWithBudget (B : ℚ) : List Bool := D.encode ++ encRat B

end RatNetwork

/-- Encoding of a commodity–edge flow with rational entries. -/
def encEdgeFlow {nI nE : ℕ} (X : Fin nI × Fin nE → ℚ) : List Bool :=
  encTable (fun i => encTable (fun e => encRat (X (i, e))) (fun e : Fin nE => e)) (fun i : Fin nI => i)

/-- Encoding of a list of `n + 1` rational knots with their commodity–edge flows. -/
def encCurve {nI nE : ℕ} (n : ℕ) (t : Fin (n + 1) → ℚ) (X : Fin (n + 1) → Fin nI × Fin nE → ℚ) :
    List Bool :=
  encNat n ++ encTable encRat t ++ encTable (fun Xk => encEdgeFlow Xk) X

/-- Encoding of an interval `[lo, hi]` (`hi = some h`) or `[lo, ∞)` (`hi = none`). -/
def encInterval (lo : ℚ) (hi : Option ℚ) : List Bool :=
  encRat lo ++ match hi with
    | none => [false]
    | some h => true :: encRat h

/-- `f` is computable in polynomial time by a Mathlib `TM2` Turing machine on bit strings. -/
def PolyTimeBits (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) f)

end CarbonPricingTraffic


