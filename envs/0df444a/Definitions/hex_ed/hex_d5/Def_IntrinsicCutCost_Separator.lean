-- Prove2me | Definitions.hex_ed.hex_d5.Def_IntrinsicCutCost_Separator
-- name    : IntrinsicCutCost_Separator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:07.583631+00:00
-- url     : https://prove2.me/theorems/edd52a00-f852-5200-97ad-d51aeefcde4d
-- title:
--   Weighted separators, clique minors, the $(\alpha,\eta)$ condition and $K_\eta$
-- statement:
--   **Definition D.1.** A hardware graph has **weighted separators of size $s$** if every induced subgraph (on a vertex set $W$) and every nonnegative vertex weight admit a set $X\subseteq W$ with $|X|\le s$ such that $W\setminus X=A\sqcup B$ with no edge between $A$ and $B$ and each side of weight at most two thirds of the weight of $W$.
--
--   **Definition D.2.** A stabilizer space $S$ on $n$ data qubits has **parameters $(\alpha,\eta)$**, $\alpha>0$, $0<\eta\le1$, if $\chi_U(S)\ge\alpha|U|$ whenever $\eta n/8<|U|\le\eta n/2$.
--
--   A graph has a **$K_h$ minor** if it has $h$ pairwise disjoint nonempty connected vertex sets with an edge between every two of them. Finally $K_\eta=\lceil\log_{3/2}(2/\eta)\rceil$ (eq. (D.26)) and $\Delta_{hw}$ is the maximum degree.
--
--   These are the hypotheses of the separator depth bounds of Appendix D.3.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Definitions D.1 and D.2, p. 59; eq. (D.26), p. 59; Corollary D.4, p. 60

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

/-!
Weighted separators, clique minors and the `(α, η)` condition (Chu, arXiv:2609.39705v2,
Definitions D.1 and D.2, p. 59; Theorem D.3, eq. (D.26)).
-/

noncomputable section

namespace IntrinsicCutCost

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Definition D.1 for one hardware graph: every induced subgraph (on a vertex set `W`) and every
nonnegative vertex weight admit a separator `X ⊆ W` with `|X| ≤ s` such that `W ∖ X` splits into
two sides `A ⊔ B` with no edge between them, each side of weight at most two thirds of the total
weight of `W`. -/
def HasWeightedSeparators (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ (W : Finset V) (wt : V → ℝ), (∀ v, 0 ≤ wt v) →
    ∃ X ⊆ W, (X.card : ℝ) ≤ s ∧ ∃ A B : Finset V, A ∪ B = W \ X ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      ∑ v ∈ A, wt v ≤ (2 / 3 : ℝ) * ∑ v ∈ W, wt v ∧
      ∑ v ∈ B, wt v ≤ (2 / 3 : ℝ) * ∑ v ∈ W, wt v

/-- Definition D.2: the stabilizer space `S` on `n = |D|` data qubits has parameters `(α, η)`:
`χ_U(S) ≥ α|U|` whenever `ηn/8 < |U| ≤ ηn/2`. -/
def HasParams (S : Submodule (ZMod 2) (BinVec D)) (α η : ℝ) : Prop :=
  0 < α ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ U : Finset D, η * Fintype.card D / 8 < (U.card : ℝ) → (U.card : ℝ) ≤ η * Fintype.card D / 2 →
      α * U.card ≤ (chi S (U : Set D) : ℝ)

/-- The graph has a `K_h` minor: `h` pairwise disjoint nonempty vertex sets, each inducing a
connected subgraph, with an edge between every two of them. -/
def HasCliqueMinor (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ B : Fin h → Finset V,
    (∀ i, (B i).Nonempty ∧ (G.induce (B i : Set V)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- `K_η = ⌈log_{3/2}(2/η)⌉` (eq. (D.26), p. 59). -/
def Keta (η : ℝ) : ℕ := ⌈Real.logb (3 / 2) (2 / η)⌉₊

/-- Maximum degree of a finite graph. -/
def maxDeg (G : SimpleGraph V) : ℕ := by
  classical
  exact G.maxDegree

end IntrinsicCutCost

end


