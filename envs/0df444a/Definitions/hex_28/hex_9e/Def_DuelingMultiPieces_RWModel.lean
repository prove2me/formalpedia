-- Prove2me | Definitions.hex_28.hex_9e.Def_DuelingMultiPieces_RWModel
-- name    : DuelingMultiPieces_RWModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:40:24.277491+00:00
-- url     : https://prove2.me/theorems/289e3c28-4013-5e7b-ba09-b709207d4f75
-- title:
--   ε-Stackelberg allocations (Definition 1) and the Robertson–Webb query model
-- statement:
--   1. **ε-Stackelberg** (Definition 1): a k-cut allocation (alternating partition of a cut vector, Alice receiving bin $b$) is envy-free, $V_A(Z_A)\ge V_A(Z_B)$ and $V_B(Z_B)\ge V_B(Z_A)$, and $V_A(Z_A)\ge u^*_A(k)-\varepsilon$.
--   2. **Queries** (p. 5): $\mathrm{Cut}_i(\alpha)$ returns the leftmost $y\in[0,1]$ with $V_i([0,y])=\alpha$ and makes $y$ a cut point; $\mathrm{Eval}_i(y)$ returns $V_i([0,y])$ for an established cut point $y$.
--   3. A **deterministic protocol** is a decision tree of such queries ending in an output: $k$ established cut points and the bin Alice receives. Its execution on $(v_A,v_B)$ yields the output and the number of queries asked; it succeeds if the output is ε-Stackelberg.
--   4. A **randomized protocol** is a probability space of coin outcomes with a deterministic protocol for each outcome. It is valid on an input class if on every input the success event and the query count are measurable and success has probability $\ge9/10$.
--   5. The **randomized query complexity** is the infimum over valid randomized protocols of the worst case over inputs of the expected number of queries (p. 6).
--
--   **Formalization Note** The endpoints $0,1$ are established cut points from the start; a query with $\alpha\notin[0,1]$, an index that is not an established cut point, or an output that is not a nondecreasing cut vector counts as a failure.
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Section 3.3 and Definition 1 (pp. 5–6)

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model

namespace DuelingMultiPieces

/-!
# ε-Stackelberg allocations and the Robertson–Webb query model

Brânzei and Phillips, *Dueling over Multiple Pieces of Dessert*, arXiv:2602.11486v1: the RW
query model and randomized query complexity (Section 3.3, pp. 5–6), Definition 1 (p. 6).

**Formalization Note.**
* `IsEpsStackelberg k ε vA vB x b` (Definition 1): the alternating partition of the cut vector `x`
  with Alice receiving bin `b` and Bob bin `b.rev` is envy-free (`V_A(Z_A) ≥ V_A(Z_B)` and
  `V_B(Z_B) ≥ V_B(Z_A)`, the model's definition on p. 3) and `V_A(Z_A) ≥ u*_A(k) − ε`.
* Players are indexed by `Fin 2`: `0` is Alice, `1` is Bob.
* `cutPoint v α` answers `Cut(α)`: the leftmost `y ∈ [0,1]` with `V([0,y]) = α` (footnote 1, p. 5);
  `prefixValue v y = V([0,y])` answers `Eval(y)`.
* A deterministic protocol is a decision tree (`Protocol k`): a `cut i α` node asks `Cut_i(α)` and
  continues with the returned point `y`, which becomes a cut point; an `eval i j` node asks
  `Eval_i(y)` for the `j`-th established cut point `y` and continues with the answer; an `output`
  node names `k` established cut points (by index) and the bin Alice receives. The endpoints `0`
  and `1` of the cake are established from the start. A query with `α ∉ [0,1]`, an index that is
  not an established cut point, or an output that is not a nondecreasing cut vector counts as a
  failure.
* `run vA vB P` executes `P` on the input `(vA, vB)` and returns the output (or `none` on a
  failure) and the number of queries asked. Every path of the tree is finite.
* A randomized protocol (`RandProtocol k`) is a probability space `(Ω, P)` of coin tosses together
  with a deterministic protocol for each outcome `ω`; this includes protocols that toss coins
  between queries. `IsValidRand R ε I` requires, for every input in the class `I`, that the success
  event and the query count be measurable in `ω` and that the output be ε-Stackelberg with
  probability at least `9/10` (p. 6).
* `randQueryComplexity k ε I` is the infimum, over valid randomized protocols, of the worst case
  over inputs in `I` of the expected number of queries (p. 6), in `ℝ≥0∞`.
-/

open MeasureTheory Set
open scoped ENNReal

/-- Definition 1 (p. 6): the alternating partition of `x`, Alice receiving bin `b` and Bob bin
`b.rev`, is envy-free and gives Alice at least `u*_A(k) − ε`. -/
def IsEpsStackelberg (k : ℕ) (ε : ℝ) (vA vB : ℝ → ℝ) (x : CutVec k) (b : Fin 2) : Prop :=
  pieceValue vA (altPiece x.1 b.rev) ≤ pieceValue vA (altPiece x.1 b) ∧
    pieceValue vB (altPiece x.1 b) ≤ pieceValue vB (altPiece x.1 b.rev) ∧
      stackValue (kCutGame k) vA vB - ε ≤ pieceValue vA (altPiece x.1 b)

/-- `V([0,y])`, the answer to `Eval(y)`. -/
noncomputable def prefixValue (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  pieceValue v (Icc 0 y)

/-- The answer to `Cut(α)`: the leftmost `y ∈ [0,1]` with `V([0,y]) = α` (footnote 1, p. 5). -/
noncomputable def cutPoint (v : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ prefixValue v y = α}

/-- The density of player `i` (`0` = Alice, `1` = Bob). -/
def player (vA vB : ℝ → ℝ) (i : Fin 2) : ℝ → ℝ :=
  if i = 0 then vA else vB

/-- A deterministic Robertson–Webb protocol for the k-cut problem (a decision tree). -/
inductive Protocol (k : ℕ) : Type
  /-- Ask `Cut_i(α)`; continue with the returned point. -/
  | cut (i : Fin 2) (α : ℝ) (next : ℝ → Protocol k)
  /-- Ask `Eval_i(y)` for the `j`-th established cut point `y`; continue with the answer. -/
  | eval (i : Fin 2) (j : ℕ) (next : ℝ → Protocol k)
  /-- Output the cut vector formed by the established cut points with the given indices, and the
  bin Alice receives. -/
  | output (idx : Fin k → ℕ) (aliceBin : Fin 2)

open Classical in
/-- Execute a protocol on `(vA, vB)` with established cut points `pts`: the output (`none` on a
failure) and the number of queries asked. -/
noncomputable def run {k : ℕ} (vA vB : ℝ → ℝ) :
    Protocol k → List ℝ → Option ((Fin k → ℝ) × Fin 2) × ℕ
  | .cut i α next, pts =>
    if α ∈ Icc (0 : ℝ) 1 then
      let y := cutPoint (player vA vB i) α
      let r := run vA vB (next y) (pts ++ [y])
      (r.1, r.2 + 1)
    else (none, 1)
  | .eval i j next, pts =>
    if j < pts.length then
      let r := run vA vB (next (prefixValue (player vA vB i) (pts.getD j 0))) pts
      (r.1, r.2 + 1)
    else (none, 1)
  | .output idx b, pts =>
    if ∀ i, idx i < pts.length then (some (fun i => pts.getD (idx i) 0, b), 0) else (none, 0)

/-- The number of queries the protocol asks on input `(vA, vB)` (cut points `0, 1` established). -/
noncomputable def numQueries {k : ℕ} (P : Protocol k) (vA vB : ℝ → ℝ) : ℕ :=
  (run vA vB P [0, 1]).2

/-- The protocol outputs an ε-Stackelberg k-cut allocation on input `(vA, vB)`. -/
def Succeeds {k : ℕ} (P : Protocol k) (ε : ℝ) (vA vB : ℝ → ℝ) : Prop :=
  ∃ (x : CutVec k) (b : Fin 2), (run vA vB P [0, 1]).1 = some (x.1, b) ∧
    IsEpsStackelberg k ε vA vB x b

/-- A randomized RW protocol: a probability space of coin tosses and a deterministic protocol for
every outcome. -/
structure RandProtocol (k : ℕ) where
  /-- The coin-toss space. -/
  Ω : Type
  /-- Its σ-algebra. -/
  [mΩ : MeasurableSpace Ω]
  /-- The probability measure of the coins. -/
  P : Measure Ω
  [isProb : IsProbabilityMeasure P]
  /-- The deterministic protocol run on coin outcome `ω`. -/
  π : Ω → Protocol k

attribute [instance] RandProtocol.mΩ

/-- Expected number of queries of a randomized protocol on input `(vA, vB)`. -/
noncomputable def expQueries {k : ℕ} (R : RandProtocol k) (vA vB : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ((numQueries (R.π ω) vA vB : ℕ) : ℝ≥0∞) ∂(R.P)

/-- A randomized protocol finds an ε-Stackelberg allocation with probability at least `9/10` on
every input `(vA, vB)` of the class `I` (with measurable success event and query count). -/
def IsValidRand {k : ℕ} (R : RandProtocol k) (ε : ℝ) (I : (ℝ → ℝ) → (ℝ → ℝ) → Prop) : Prop :=
  ∀ vA vB, I vA vB →
    MeasurableSet {ω | Succeeds (R.π ω) ε vA vB} ∧
      Measurable (fun ω => numQueries (R.π ω) vA vB) ∧
        (9 / 10 : ℝ≥0∞) ≤ R.P {ω | Succeeds (R.π ω) ε vA vB}

/-- Randomized query complexity of computing an ε-Stackelberg k-cut allocation on the input class
`I` (p. 6): infimum over valid randomized protocols of the worst-case expected query count. -/
noncomputable def randQueryComplexity (k : ℕ) (ε : ℝ) (I : (ℝ → ℝ) → (ℝ → ℝ) → Prop) : ℝ≥0∞ :=
  ⨅ (R : RandProtocol k) (_ : IsValidRand R ε I), ⨆ (vA : ℝ → ℝ) (vB : ℝ → ℝ) (_ : I vA vB),
    expQueries R vA vB

end DuelingMultiPieces


