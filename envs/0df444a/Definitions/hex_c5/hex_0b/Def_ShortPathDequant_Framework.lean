-- Prove2me | Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
-- name    : ShortPathDequant_Framework
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:13.570414+00:00
-- url     : https://prove2.me/theorems/c50b017c-5b23-5208-9470-126c5bd34f23
-- title:
--   Conditioning-and-search, ranking and descending-loop processes with step counts
-- statement:
--   This module defines the generic randomized procedures of Section 2 and Appendices B and C, together with their running times. Running time is measured in elementary steps whose costs are given as data.
--
--   1. **Conditioning-and-search (Theorem 2.1).** Iteration $i$ draws a sample $X_i$ at sampler cost $C_i$ and exhaustively searches the region $N(X_i)$ at cost $\mathrm{searchCost}(X_i)$. The procedure stops after the first iteration whose region contains some $y$ with $f(y)=1$. The total running time is the sum of the costs of the executed iterations, and it is $\infty$ if no iteration ever succeeds.
--   2. **Rejection-sampling conditioning-and-search (Corollary 2.3).** Each raw uniform sample $z_j$ of the ambient space costs $p$ (the draw and its membership test in $T$). A raw sample in $T$ is accepted and its region is searched. The procedure stops at the first accepted sample whose region contains some $y$ with $f(y)=1$. Its output is that $y$.
--   3. **The ranking algorithm (Theorem B.1).** A valid choice of "the $K$ samples of smallest $H$-value" among the first $N$ samples is any set $R$ of $K$ sample indices none of whose values exceeds a value outside $R$; this covers arbitrary tie-breaking. The algorithm examines all samples and the regions of the retained ones. It outputs an optimum exactly when every point of minimum $H$-value among the examined points is a global minimizer of $H$. Its cost is $N$ evaluations plus the sizes of the searched regions.
--   4. **The descending loop (Theorem C.1).** The loop runs $r=R,R-1,\dots,1$ and halts at the first stage with a non-NULL output. The halting stage is the largest $r\in\{1,\dots,R\}$ with $y_r\neq\mathrm{NULL}$. The cost up to termination is the sum of the costs of the stages $R,\dots,r$.
--
--   These are the procedures whose running times and success probabilities the theorems bound.
--
--   **Formalization Note** Costs live in $[0,\infty]$, so that a procedure that never stops has infinite running time. None of the procedures reads an optimum or a successful set.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem 2.1 and Corollary 2.3 (pp. 8–9), Theorem B.1 (p. 34), Theorem C.1 (p. 36), p. 8–36 (PDF 10–38)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic

/-!
# The conditioning-and-search processes, the ranking reduction and the descending loop

Le Gall and Tamaki, *Dequantizing Short-Path Quantum Algorithms*, arXiv:2604.12131v1,
Section 2.1 (pp. 8–9, PDF 10–11: Theorem 2.1, Corollaries 2.2–2.3), Appendix B
(p. 34, PDF 36: Theorem B.1) and Appendix C (p. 36, PDF 38: Theorem C.1).

**Cost model.** Running time is counted in elementary steps, with the costs of the elementary
operations supplied as parameters: the cost `C i` of the `i`-th sampler call, the cost
`searchCost x` of exhaustively searching the region attached to `x`, the cost `p` of one raw
uniform sample together with its membership test. For the concrete algorithms of the paper
(Sections 4.1, 4.2, Appendices B, C) one step is one evaluation of the objective `H` (with a
membership test) or one enumerated point of a search region; under the paper's standing
assumption that instances have encoding length `poly(n)`, one step costs `poly(n)` time.

Every process below reads only the data it is given (samples, the set `T`, the regions, the target
predicate, the objective); never an optimum or a successful set.
-/

noncomputable section

namespace ShortPathDequant

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {α : Type*}

/-! ### Theorem 2.1: repeated sample-and-search with a general sampler -/

/-- Iteration `i` of the abstract conditioning-and-search algorithm succeeds when the region `N(x)`
of its sample `x` contains some `y` with `f(y) = 1`. -/
def csSucceeds (region : α → Finset α) (f : α → Bool) (x : α) : Prop :=
  ∃ y ∈ region x, f y = true

open Classical in
/-- Total running time of the abstract conditioning-and-search algorithm of Theorem 2.1 (p. 8):
iteration `i` draws the sample `X i` at sampler cost `C i`, then exhaustively searches
`region (X i)` at cost `searchCost (X i)`; the algorithm stops after the first iteration whose
search finds some `y` with `f(y) = 1`. Iteration `i` is executed iff no earlier iteration
succeeded; the total is `∞` if no iteration ever succeeds. -/
def csSteps (region : α → Finset α) (f : α → Bool) (searchCost : α → ℝ≥0∞)
    (X : ℕ → α) (C : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, if (∀ j < i, ¬ csSucceeds region f (X j)) then C i + searchCost (X i) else 0

/-! ### Corollary 2.3: rejection sampling from the ambient space -/

/-- A raw sample `x` ends the rejection-sampling conditioning-and-search algorithm when it passes
the membership test `x ∈ T` and the search of `region x` finds some `y` with `f(y) = 1`. -/
def rsAccepts (T : Finset α) (region : α → Finset α) (f : α → Bool) (x : α) : Prop :=
  x ∈ T ∧ ∃ y ∈ region x, f y = true

open Classical in
/-- Total running time of conditioning-and-search with rejection sampling (Corollary 2.3, p. 9) on
the raw uniform samples `z 0, z 1, …` of the ambient space: every executed raw sample costs `p`
(the draw and the membership test in `T`); a sample that lies in `T` is accepted and its region is
searched at cost `searchCost`; the algorithm stops after the first accepted sample whose search
finds some `y` with `f(y) = 1`. Raw sample `j` is executed iff no earlier raw sample ended the
algorithm; the total is `∞` if the algorithm never stops (and `p > 0`). -/
def rsSteps (T : Finset α) (region : α → Finset α) (f : α → Bool) (p : ℝ≥0∞)
    (searchCost : α → ℝ≥0∞) (z : ℕ → α) : ℝ≥0∞ :=
  ∑' j, if (∀ i < j, ¬ rsAccepts T region f (z i)) then
      p + (if z j ∈ T then searchCost (z j) else 0)
    else 0

open Classical in
/-- The output of conditioning-and-search with rejection sampling: the point `y` with `f(y) = 1`
found in the region of the first raw sample that ends the algorithm (`none` if it never stops). -/
def rsOutput (T : Finset α) (region : α → Finset α) (f : α → Bool) (z : ℕ → α) : Option α :=
  if h : ∃ j, rsAccepts T region f (z j) then
    some (Classical.choose (Nat.find_spec h).2)
  else none

/-! ### Theorem B.1: the ranking-based reduction -/

/-- `R` is a valid choice of "the `K` sampled points with smallest `H`-value" among the first `N`
samples `z 0, …, z (N−1)` (samples with repetition, ties broken arbitrarily): a set of `K` sample
indices none of whose values exceeds the value of a sample index outside it. -/
def IsKSmallest (H : α → ℝ) (z : ℕ → α) (N K : ℕ) (R : Finset ℕ) : Prop :=
  R ⊆ Finset.range N ∧ R.card = K ∧
    ∀ i ∈ R, ∀ j ∈ Finset.range N, j ∉ R → H (z i) ≤ H (z j)

open Classical in
/-- All points examined by the ranking algorithm: the `N` sampled points and the regions of the
retained ones. -/
def rankExamined (z : ℕ → α) (N : ℕ) (region : α → Finset α) (R : Finset ℕ) : Finset α :=
  (Finset.range N).image z ∪ R.biUnion fun i => region (z i)

open Classical in
/-- The ranking algorithm, outputting "a point of minimum `H`-value among all examined points",
outputs an optimum point of `H`: every point of minimum `H`-value among the examined points is a
global minimizer of `H`. -/
def rankOutputsOptimum (H : α → ℝ) (z : ℕ → α) (N : ℕ) (region : α → Finset α)
    (R : Finset ℕ) : Prop :=
  ∀ y ∈ rankExamined z N region R, (∀ y' ∈ rankExamined z N region R, H y ≤ H y') →
    ∀ x, H y ≤ H x

/-- Running time of the ranking algorithm in steps: `N` evaluations of `H` on the samples, plus one
step per point of the region of every retained sample. -/
def rankCost (z : ℕ → α) (N : ℕ) (region : α → Finset α) (R : Finset ℕ) : ℕ :=
  N + ∑ i ∈ R, (region (z i)).card

/-! ### Theorem C.1: the descending loop over candidate bounds -/

/-- The stage at which the loop `r = R, R − 1, …, 1` (halting at the first `r` with
`y_r ≠ NULL`) halts: the largest `r ∈ {1, …, R}` with `y r ≠ none`, or `none` if every stage
returns `NULL`. -/
def descStage {β : Type*} (R : ℕ) (y : ℕ → Option β) : Option ℕ :=
  if h : ((Finset.Icc 1 R).filter fun r => (y r).isSome).Nonempty then
    some (((Finset.Icc 1 R).filter fun r => (y r).isSome).max' h)
  else none

/-- The output `y_{r}` of the loop at its halting stage (`none` if it never halts). -/
def descOutput {β : Type*} (R : ℕ) (y : ℕ → Option β) : Option β :=
  (descStage R y).bind y

/-- Total running time of the loop up to termination: the sum of the costs of the executed stages
`R, R − 1, …, r` (all stages `R, …, 1` when no stage halts the loop). -/
def descCost {β M : Type*} [AddCommMonoid M] (R : ℕ) (y : ℕ → Option β) (c : ℕ → M) : M :=
  ∑ r ∈ Finset.Icc ((descStage R y).getD 1) R, c r

end ShortPathDequant


