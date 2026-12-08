-- Prove2me | Definitions.hex_11.hex_7e.Def_ColourCodeMWD_Tasks
-- name    : ColourCodeMWD_Tasks
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:17.024963+00:00
-- url     : https://prove2.me/theorems/117eb2ff-afca-57b4-a654-60344f55d1f6
-- title:
--   Encoded decoding problems: bulk minimum weight decoding, the two threshold problems of Lemma 2, the logical-flip task of Theorem 3
-- statement:
--   The decoding problems of Section II (p. 2) as encoded tasks.
--
--   **Bulk (infinite lattice).** A syndrome $S\subset\mathbb Z^2$ is written node by node in lexicographic order, each coordinate as a sign bit and its absolute value in unary. `bulkSearchTask`: given $S$, the accepted answers are `[false]` when no error-set generates $S$, and otherwise `true` followed by the triangles of some minimum weight decoding of $S$ (each triangle written as its orientation bit and its southwest node, any order, no repetition); every minimum weight decoding is accepted. `BulkThresholdYes (S, k)`: some error-set with $\partial E = S$ has $|E| \le k$; the instance is encoded as the syndrome followed by $k$ in binary.
--
--   **Finite (triangular colour codes).** `FiniteThresholdYes ((k, σ), w)`: in the published triangular code `colorCodeZ k` (distance $2k+1$) some allowed error with syndrome $σ$ has weight at most $w$; encoded by the published `encodeDecodingInstance` followed by $w$ in binary. `MinimumDecodingFlipsLogical (k, σ)`: some (equivalently every) minimum-weight error for $σ$ has odd weight, i.e. flips the logical given by the product over all data qubits (p. 2); false when no error has syndrome $σ$. `logicalFlipTask`: the only accepted answer is the bit `[true]` or `[false]` saying whether the minimum weight decoding flips the logical.
--
--   Formalization Note: `colorCodeZ` names its errors Z and its checks X; the incidence (each triangle meets its vertex checks) is the paper's for X-errors and Z-checks, so the problems coincide after renaming X ↔ Z.
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Section II, p. 2

import Mathlib
import Definitions.hex_8e.hex_f5.Def_ColourCodeMWD_Lattice
import Definitions.hex_66.hex_a2.Def_QECDecodingHardness_AllThree_search_hardness
import Definitions.hex_4c.hex_3b.Def_IntractableCoding_Weights_NPComplete

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-! # The decoding problems of Theorem 1, Lemma 2 and Theorem 3 as encoded tasks

Walters–Turner, arXiv:2603.04234v1, Section II, p. 2.

* Bulk (infinite lattice, no boundary): a syndrome is a finite set of nodes of `ℤ × ℤ`,
  written out node by node with every signed coordinate in **unary**, so that the input
  length is polynomially related to the syndrome's size and diameter (the paper measures
  hardness "with respect to the diameter D", p. 2). Thresholds are in binary.
* Finite (triangular 6.6.6 family of every odd distance `2k+1`): the published
  `QECDecodingHardness.AllThree.colorCodeZ k` with its published nonsuccinct instance
  encoding `encodeDecodingInstance`. That model names the errors Z and the checks X; the
  incidence (each triangle meets its three vertex checks) is the paper's for X-errors and
  Z-checks, so the two problems coincide after renaming X ↔ Z. -/

/-- A signed integer: a sign bit (`true` for `z ≥ 0`), then `|z|` in unary, then `false`. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (0 ≤ z) :: (List.replicate z.natAbs true ++ [false])

/-- A node `(u, v)`: both coordinates in signed unary. -/
def encodePoint (p : Point) : List Bool := encodeInt p.1 ++ encodeInt p.2

/-- A triangle: its orientation bit, then its southwest node. -/
def encodeTriangle (t : Triangle) : List Bool := t.1 :: encodePoint t.2

/-- A list of nodes: each node is preceded by `true`; the list ends with `false`. -/
def encodePointList (l : List Point) : List Bool :=
  l.flatMap (fun p => true :: encodePoint p) ++ [false]

/-- A bulk syndrome, listed in the canonical (lexicographic) order of its nodes. -/
def encodeSyndrome (S : Finset Point) : List Bool :=
  encodePointList ((S.image toLex).sort (· ≤ ·) |>.map ofLex)

/-- An answer of the bulk search task: either `[false]` (no error-set generates `S`), or
`true` followed by the triangles of a minimum weight decoding of `S`, each preceded by
`true`, in any order without repetition. Every minimum weight decoding is accepted. -/
def BulkMinimumAnswer (S : Finset Point) (answer : List Bool) : Prop :=
  (answer = [false] ∧ ¬ ∃ E : Finset Triangle, Generates E S) ∨
  ∃ (E : Finset Triangle) (l : List Triangle), IsMinimumWeightDecoding S E ∧ l.Nodup ∧
    l.toFinset = E ∧ answer = true :: (l.flatMap (fun t => true :: encodeTriangle t) ++ [false])

/-- **Theorem 1 (a), the bulk search problem** (p. 2): given a finite syndrome `S` of the
infinite hexagonal colour code (unary coordinates), output a minimum weight decoding of
`S`, or report that no error-set generates `S`. -/
def bulkSearchTask : EncodedSearchTask where
  Query := Finset Point
  encode := encodeSyndrome
  accepts := BulkMinimumAnswer

/-- Instances `(S, k)` of the bulk threshold problem of Lemma 2: the syndrome as in
`encodeSyndrome`, followed by the threshold `k` in binary (`Nat.bits`, least significant
bit first). -/
def encodeBulkThreshold (I : Finset Point × ℕ) : List Bool :=
  encodeSyndrome I.1 ++ Nat.bits I.2

/-- **Lemma 2 (a)** (p. 2): "is the syndrome `S` generated by a set of at most `k` errors",
in the infinite lattice. -/
def BulkThresholdYes (I : Finset Point × ℕ) : Prop :=
  ∃ E : Finset Triangle, Generates E I.1 ∧ E.card ≤ I.2

/-- Instances of the finite threshold problem of Lemma 2: an order `k` and a syndrome of
`colorCodeZ k` (published encoding), followed by the threshold in binary. -/
def encodeFiniteThreshold (I : DecodingInstance .colorCodeZ × ℕ) : List Bool :=
  encodeDecodingInstance I.1 ++ Nat.bits I.2

/-- **Lemma 2 (b)** (p. 2): in the triangular colour code of order `k` (distance `2k+1`),
is the syndrome generated by at most `w` errors. -/
def FiniteThresholdYes (I : DecodingInstance .colorCodeZ × ℕ) : Prop :=
  ∃ e : Error (colorCodeZ I.1.1),
    Allowed (colorCodeZ I.1.1) e ∧ syndrome (colorCodeZ I.1.1) e = I.1.2 ∧
      errorWeight e ≤ I.2

/-- The minimum weight decoding of the instance flips the logical: some (equivalently,
every) minimum-weight error for the syndrome has an odd number of errors. The logical
operator is the product over all data qubits (p. 2: "the Z-logical is flipped if an odd
number of X-errors have occurred"). False for a syndrome that no error generates. -/
def MinimumDecodingFlipsLogical (I : DecodingInstance .colorCodeZ) : Prop :=
  ∃ e : Error (colorCodeZ I.1),
    IsMinimumError (colorCodeZ I.1) I.2 e ∧ Odd (errorWeight e)

/-- **Theorem 3, the logical-flip decision task** (p. 2): given an order `k` and a syndrome
of the triangular colour code `colorCodeZ k`, the only accepted answer is the one bit
`[true]` if the minimum weight decoding flips the logical and `[false]` otherwise. -/
def logicalFlipTask : EncodedSearchTask where
  Query := DecodingInstance .colorCodeZ
  encode := encodeDecodingInstance
  accepts I a :=
    (a = [true] ∧ MinimumDecodingFlipsLogical I) ∨
      (a = [false] ∧ ¬ MinimumDecodingFlipsLogical I)

end ColourCodeMWD


