-- Prove2me | Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
-- name    : ExplainInfoDesign_IntervalPartitional
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:04.070493+00:00
-- url     : https://prove2.me/theorems/22669a17-71c0-5de7-981b-2c6f5ca2699b
-- title:
--   K-interval-partitional policies, OPT^part_I(K) (Definition 2.2, eq. (2))
-- statement:
--   **Definition 2.2** (p. 9). For $A=(a_1,\dots,a_K)\in\mathcal A_K=\{0\le a_1\le\dots\le a_{K-1}\le a_K=1\}$, $a_0=0$, the $K$-partitional policy $\pi_A$ sends a unique signal for all states in each interval $(a_{i-1},a_i)$; at the cut points it may send any signal (footnote 5). `IsIntervalPartitionalOn lo hi K π` is the same notion on an interval $[lo,hi]$ (used for Lemma 3.1), and `IsIntervalPartitional K π` is the case $[0,1]$.
--
--   $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)=\max_{A\in\mathcal A_K}U(\pi_A)$ (eq. (2)), written as a real supremum over the $K$-interval-partitional schemes.
--
--   `unifPartUtil u [a_0, …, a_k]` is the expected utility under the uniform prior on $[0,1]$ of the interval partition with consecutive cut points $a_0\le\dots\le a_k$: $\sum_j(a_j-a_{j-1})\,u\big((a_{j-1}+a_j)/2\big)$ (each interval has probability its length and posterior mean its midpoint). It is used for the policies (4) and (5) of Section 3.2.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Definition 2.2 and eq. (2), p. 9 (PDF 10); eqs. (4)-(5), pp. 13-14

import Mathlib
import Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling

open MeasureTheory Set

namespace ExplainInfoDesign

/-- `π` is a `K`-interval-partitional policy on `[lo, hi]` (Definition 2.2, p. 9, with `[0, 1]`
replaced by `[lo, hi]`): there are cut points `lo = a_0 ≤ a_1 ≤ ⋯ ≤ a_K = hi` such that, for each
`i ∈ [K]`, all states of the interval `(a_{i-1}, a_i)` receive the same signal (signal `i - 1` of
`Fin K`) with probability one. States at the cut points may receive an arbitrary signal
(footnote 5). -/
def IsIntervalPartitionalOn (lo hi : ℝ) (K : ℕ) (π : Scheme ℝ K) : Prop :=
  ∃ a : ℕ → ℝ, a 0 = lo ∧ a K = hi ∧ (∀ i < K, a i ≤ a (i + 1)) ∧
    ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1

/-- `π` is a `K`-(interval-)partitional information policy `π_A`, `A ∈ A_K` (Definition 2.2,
p. 9): `A_K = {(a_1, …, a_K) : 0 ≤ a_1 ≤ ⋯ ≤ a_{K-1} ≤ a_K = 1}`, `a_0 = 0`, and `π_A` sends a
unique signal for all states in each interval `(a_{i-1}, a_i)`. -/
def IsIntervalPartitional (K : ℕ) (π : Scheme ℝ K) : Prop :=
  IsIntervalPartitionalOn 0 1 K π

/-- `OPT^part_I(K) = max_{A ∈ A_K} U(π_A)` (eq. (2), p. 9).

**Formalization Note.** A real supremum over the `K`-interval-partitional schemes; the
signals at the (prior-null) cut points are left free as in footnote 5. -/
noncomputable def OPTpart (F : Measure ℝ) (u : ℝ → ℝ) (K : ℕ) : ℝ :=
  ⨆ π : {π : Scheme ℝ K // IsIntervalPartitional K π}, expUtil F u π.1

/-- The expected utility, under the uniform prior on `[0, 1]`, of the interval-partitional
policy with consecutive cut points `a = [a_0, a_1, …, a_k]`: each interval `[a_{j-1}, a_j]` is
sent with probability `a_j - a_{j-1}` and induces its midpoint as posterior mean, so the utility
is `Σ_j (a_j - a_{j-1}) · u((a_{j-1} + a_j) / 2)` (used for the policies (4) and (5) of
Section 3.2, pp. 13-14). -/
noncomputable def unifPartUtil (u : ℝ → ℝ) (a : List ℝ) : ℝ :=
  (List.zipWith (fun x y => (y - x) * u ((x + y) / 2)) a a.tail).sum

end ExplainInfoDesign


