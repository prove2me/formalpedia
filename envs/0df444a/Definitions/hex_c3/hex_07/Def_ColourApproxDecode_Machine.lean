-- Prove2me | Definitions.hex_c3.hex_07.Def_ColourApproxDecode_Machine
-- name    : ColourApproxDecode_Machine
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:57:04.834424+00:00
-- url     : https://prove2.me/theorems/c30709c3-678b-5e92-b185-7e88df8a5bf1
-- title:
--   Algorithms as logarithmic-cost RAM programs: input and output encodings of syndromes and error-sets
-- statement:
--   Algorithms are programs of the published logarithmic-cost RAM; the input list is loaded into registers $0,1,\dots$ and the running time is the total logarithmic cost until halting. A polynomial bound is $c\,(d+1)^p$ with $c,p$ fixed with the program. Integers are written as naturals by $z\ge0\mapsto 2z$, $z<0\mapsto -2z-1$.
--
--   * Bounded code: input $k$, then the syndrome bits of the checks in the published order; output the indicator of the error-set over the published qubit list.
--   * Infinite lattice (Proposition 2): input the number of defects and their coordinates, translated so that all coordinates are natural and both minima are $0$ (p. 4: "By translation we may assume …"); output the number $m$ of faces and, for each face, its orientation bit and the encoded coordinates of its base node.
--   * Lemma 13: input $k$, the number of faces of $E$ and the faces; output in the face-list layout. Input size is the total binary length of the input list.
--
--   A $(1+\varepsilon)$-approximate decoding in the order-$k$ code is an error-set of the code generating the syndrome there with weight at most $(1+\varepsilon)$ times that of every error-set of the code generating it.
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Theorem 1 (pp. 1-2), Proposition 2 (p. 3), Lemma 13 (pp. 12-13)

import Mathlib
import Definitions.hex_3d.hex_b8.Def_ColourApproxDecode_Lattice
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

set_option autoImplicit false

/-!
# Algorithms: input and output encodings on the logarithmic-cost RAM

Mark Walters, *Approximately Decoding the Colour Code*, arXiv:2606.18035v1, Theorem 1 (pp. 1-2),
Proposition 2 (p. 3), Lemma 13 (pp. 12-13).

**Formalization Note.**
* Machine: the published deterministic logarithmic-cost RAM `MinrankTW` (registers `ℕ → ℕ`; one
  step costs `1` plus the binary lengths of every address and value it touches). Running time is
  the total logarithmic cost until halting (`MinrankTW.HaltsWithin`). The input list is loaded into
  registers `0, 1, …` by the published `CountingLinExt33.inputMem`. "Polynomial in `d`" is a bound
  `c · (d + 1)^p` with `c, p` fixed with the program; polynomial time is robust under the choice
  of a reasonable machine up to polynomial factors.
* Integers are written as natural numbers by `encInt` (`z ≥ 0 ↦ 2z`, `z < 0 ↦ -2z - 1`) and read
  back by `decInt`.
* Bounded code (Theorem 1 and the error-correction consequence): the input is `k`, then the
  syndrome bits of the checks in the order of `colorChecks k`; the output is the indicator of the
  error-set over `colorQubits k` in registers `0, 1, …` (nonzero = present).
* Infinite lattice (Proposition 2): the input is the number of defects, then the two coordinates of
  each defect, in a frame where all coordinates are natural numbers and both minima are `0`
  (`InNormalPosition`; the paper: "By translation we may assume …", p. 4). The output is a list of
  faces: register `0` holds their number `m`, registers `3j + 1, 3j + 2, 3j + 3` (`j < m`) the
  orientation bit (nonzero = down) and the two encoded coordinates of the base node of face `j`.
* Lemma 13: the input is `k`, the number of faces of `E`, then each face as three numbers (as in
  the output above); the output uses the same face-list layout. Its time bound is polynomial in
  `k` plus the logarithmic length of the input (`inputSize`).
-/

noncomputable section

namespace ColourApproxDecode

open QECDecodingHardness.AllThree MinrankTW

/-- An integer as a natural number: `z ≥ 0 ↦ 2z`, `z < 0 ↦ -2z - 1`. -/
def encInt (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Inverse of `encInt`. -/
def decInt (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

/-- A face as three numbers: orientation bit (`1` = down), encoded coordinates of its base node. -/
def encTri (t : Tri) : List ℕ := [if t.1 then 1 else 0, encInt t.2.1, encInt t.2.2]

/-- The logarithmic length of an input list (sum of the binary lengths of its entries). -/
def inputSize (l : List ℕ) : ℕ := (l.map logLen).sum

/-- Input for the order-`k` bounded colour code: `k`, then the syndrome bits of the checks in the
order of `colorChecks k`. -/
def encodeBounded (k : ℕ) (σ : Finset Node) : List ℕ :=
  k :: (colorChecks k).map (fun v => if v ∈ σ then 1 else 0)

/-- The error-set of the order-`k` code written in the final memory as an indicator over
`colorQubits k`. -/
def decodeIndicator (k : ℕ) (mem : ℕ → ℕ) : Finset Tri :=
  (((colorQubits k).zipIdx.filter (fun x => mem x.2 ≠ 0)).map Prod.fst).toFinset

/-- The list of faces written in the final memory: `m = mem 0` faces, face `j` in registers
`3j + 1, 3j + 2, 3j + 3`. -/
def decodeTriList (mem : ℕ → ℕ) : Finset Tri :=
  ((List.range (mem 0)).map (fun j =>
    ((decide (mem (3 * j + 1) ≠ 0)), (decInt (mem (3 * j + 2)), decInt (mem (3 * j + 3)))))).toFinset

/-- Input for Proposition 2: the number of defects, then the coordinates of each defect. -/
def encodeDefects (l : List (ℕ × ℕ)) : List ℕ := l.length :: l.flatMap (fun p => [p.1, p.2])

/-- The set of defects listed by `l`, as nodes of the lattice. -/
def defectSet (l : List (ℕ × ℕ)) : Finset Node :=
  (l.map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).toFinset

/-- The list (of natural-number coordinates) is translation-normalised: some defect has first
coordinate `0` and some defect has second coordinate `0` (vacuous for the empty list). -/
def InNormalPosition (l : List (ℕ × ℕ)) : Prop :=
  l ≠ [] → (∃ p ∈ l, p.1 = 0) ∧ (∃ p ∈ l, p.2 = 0)

/-- Input for Lemma 13: `k`, the number of faces, then the faces. -/
def encodeKTris (k : ℕ) (l : List Tri) : List ℕ := k :: l.length :: l.flatMap encTri

/-- `E` is an error-set of the order-`k` code generating `σ` there, of weight at most `(1 + ε)`
times that of every error-set of the code generating `σ`. -/
def IsBoundedApprox (k : ℕ) (ε : ℝ) (σ : Finset Node) (E : Finset Tri) : Prop :=
  E ⊆ qubits k ∧ boundedSyndrome k E = σ ∧
    ∀ E₀ : Finset Tri, E₀ ⊆ qubits k → boundedSyndrome k E₀ = σ →
      (E.card : ℝ) ≤ (1 + ε) * E₀.card

end ColourApproxDecode

end


