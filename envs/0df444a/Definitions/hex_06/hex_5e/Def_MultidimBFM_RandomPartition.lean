-- Prove2me | Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition
-- name    : MultidimBFM_RandomPartition
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:10:36.322485+00:00
-- url     : https://prove2.me/theorems/065eb083-7c2f-50ec-9925-904f532af1fe
-- title:
--   Random player partition, V*_j, LP*(A), (CDLP(A)) and constrained-demand answers
-- statement:
--   1. A **split** $\omega:\mathrm{Fin}\,k\to\mathrm{Bool}$ puts player $i$ in $N_2$ iff $\omega(i)=\mathrm{true}$; $U_j=\bigcup_{i\in N_j}G_i$. Placing each player independently in $N_1$ or $N_2$ with probability $1/2$ is the uniform distribution on the $2^k$ splits: $\Pr[P]=\#\{\omega:P(\omega)\}/2^k$ (p. 16, PDF 17).
--   2. $V^*$ over $A$: $\max\{v(S):S\subseteq A,\ c(S)\le B\}$; $V^*_j$ is the case $A=U_j$.
--   3. $\mathrm{LP}^*(A)$: the optimal value of (BFLP(A)) $\max\sum_{S\subseteq A}v(S)x_S$ s.t. $\sum c(S)x_S\le B$, $\sum x_S\le1$, $x\ge0$ (p. 11, p. 17).
--   4. (CDLP(A)) with price $\kappa$ and cap $\mathrm{Val}$: $\max\sum_{S\subseteq A}(v(S)-\kappa c(S))x_S$ s.t. $\sum_{S\subseteq A}v(S)x_S\le\mathrm{Val}$, $\sum x_S\le1$, $x\ge0$; optimal solutions.
--   5. A **constrained-demand answer**: any $S\in\arg\max\{v(S)-\kappa c(S):S\subseteq A,\ v(S)\le\mathrm{Val}\}$ (p. 11).
--   6. `coinProb p`: split uniformly, then a coin with $\Pr[\mathrm{true}]=p$.
--
--   **Formalization Note** $\mathrm{LP}^*(A)$ is the supremum of the objective over the feasible $x$; for $B\ge0$ the set is nonempty ($x=0$) and bounded ($\sum x\le1$), and the LP optimum is attained. (CDLP(A))'s value constraint sums over $S\subseteq A$; Theorem 2.1 prints $S\subseteq U_2$, which agrees in every use ($A=U_2$).
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 2.1's LPs and the oracles, p. 11, PDF 12; §4.1, pp. 16–17, PDF 17–18

import Mathlib
import Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting

namespace MultidimBFM

/-!
# Random player partition, `V*_j`, the LPs (BFLP(A)) and (CDLP(A)), demand maximizers

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3: Theorem 2.1's LPs (p. 11, PDF 12), the oracles (p. 11, PDF 12), the random
partition and `V*_j` (p. 16, PDF 17), `LP*(A)` (p. 17, PDF 18).

**Formalization Note.**
* A split `ω : Fin k → Bool` places player `i` in `N₂` if `ω i = true` and in `N₁` otherwise.
  Placing each player independently in `N₁` or `N₂` with probability `1/2` is the uniform
  distribution on the `2^k` splits, so `splitProb P = #{ω | P ω} / 2^k`.
* `U_j = ⋃_{i ∈ N_j} G_i` (p. 16, PDF 17).
* `vStar … A = max {v(S) : S ⊆ A, c(S) ≤ B}`; for `B ≥ 0` the family contains `∅`, so this is
  the paper's `V*_j` for `A = U_j` (p. 16, PDF 17).
* `lpStar … A` is the optimal value of (BFLP(A)): the supremum of the objective over the
  feasible `x`. A variable `x_S` exists only for `S ⊆ A` (encoded as `x_S = 0` otherwise). For
  `B ≥ 0` the feasible set contains `x = 0`, and `Σ_S x_S ≤ 1` bounds the objective by
  `max_S |v(S)|`, so the supremum is the LP optimum (it is attained, the feasible set being a
  polytope).
* (CDLP(A)) is stated with its value constraint over `S ⊆ A` (Theorem 2.1 prints `S ⊆ U₂`, a
  typo: with `A = U₂` (Algorithm XOS-BFInExp, LP (1)) both agree; see the theorem item).
* `IsCDemandMax` is the specification of a constrained demand-oracle answer
  `argmax {v(S) − κ c(S) : S ⊆ A, v(S) ≤ Val}` (p. 11, PDF 12); ties are left open, and every
  theorem quantifies over all answers.
-/

open Finset

/-- A split of the players into `N₁` (`false`) and `N₂` (`true`). -/
abbrev Split (k : ℕ) := Fin k → Bool

/-- `U₁ = ⋃_{i ∈ N₁} G_i`. -/
def U1 {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k) : Finset (Fin n) :=
  univ.filter (fun e => ω (owner e) = false)

/-- `U₂ = ⋃_{i ∈ N₂} G_i`. -/
def U2 {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k) : Finset (Fin n) :=
  univ.filter (fun e => ω (owner e) = true)

/-- Probability of an event over the uniformly random split. -/
noncomputable def splitProb {k : ℕ} (P : Split k → Prop) : ℝ := by
  classical
  exact ((univ.filter P).card : ℝ) / 2 ^ k

/-- `max {v(S) : S ⊆ A, c(S) ≤ B}`; with `A = U_j` this is `V*_j` (p. 16, PDF 17). -/
noncomputable def vStar {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (A : Finset (Fin n)) : ℝ :=
  fmax (A.powerset.filter (fun S => totalCost owner c S ≤ B)) v

/-- Feasibility for (BFLP(A)): `x ≥ 0` supported on subsets of `A`,
`Σ_S c(S) x_S ≤ B`, `Σ_S x_S ≤ 1` (p. 11, PDF 12). -/
def IsBFLPFeasible {n k : ℕ} (owner : Fin n → Fin k) (B : ℝ) (c : Profile n k)
    (A : Finset (Fin n)) (x : Finset (Fin n) → ℝ) : Prop :=
  (∀ S, 0 ≤ x S) ∧ (∀ S, ¬ S ⊆ A → x S = 0) ∧
    ∑ S, totalCost owner c S * x S ≤ B ∧ ∑ S, x S ≤ 1

/-- `LP*(A)`, the optimal value of (BFLP(A)) `max Σ_S v(S) x_S` (p. 17, PDF 18). -/
noncomputable def lpStar {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (A : Finset (Fin n)) : ℝ :=
  sSup ((fun x : Finset (Fin n) → ℝ => ∑ S, v S * x S) '' {x | IsBFLPFeasible owner B c A x})

/-- Feasibility for (CDLP(A)) with cap `Val`: `x ≥ 0` supported on subsets of `A`,
`Σ_S v(S) x_S ≤ Val`, `Σ_S x_S ≤ 1` (p. 11, PDF 12; LP (1), p. 18, PDF 19). -/
def IsCDLPFeasible {n : ℕ} (v : Finset (Fin n) → ℝ) (A : Finset (Fin n)) (Val : ℝ)
    (x : Finset (Fin n) → ℝ) : Prop :=
  (∀ S, 0 ≤ x S) ∧ (∀ S, ¬ S ⊆ A → x S = 0) ∧ ∑ S, v S * x S ≤ Val ∧ ∑ S, x S ≤ 1

/-- Objective of (CDLP(A)): `Σ_S (v(S) − κ c(S)) x_S`. -/
noncomputable def cdlpObj {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (c : Profile n k) (κ : ℝ) (x : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S, (v S - κ * totalCost owner c S) * x S

/-- `x` is an optimal solution of (CDLP(A)) with price `κ` and cap `Val`. -/
def IsCDLPOptimal {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (A : Finset (Fin n)) (κ Val : ℝ) (x : Finset (Fin n) → ℝ) : Prop :=
  IsCDLPFeasible v A Val x ∧
    ∀ y, IsCDLPFeasible v A Val y → cdlpObj owner v c κ y ≤ cdlpObj owner v c κ x

/-- `S` is a constrained-demand answer `argmax {v(S) − κ c(S) : S ⊆ A, v(S) ≤ Val}`
(p. 11, PDF 12). -/
def IsCDemandMax {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (A : Finset (Fin n)) (κ Val : ℝ) (S : Finset (Fin n)) : Prop :=
  S ⊆ A ∧ v S ≤ Val ∧
    ∀ T, T ⊆ A → v T ≤ Val → v T - κ * totalCost owner c T ≤ v S - κ * totalCost owner c S

/-- The probability vector of "split uniformly, then a coin with `P(true) = p`". -/
noncomputable def coinProb {k : ℕ} (p : ℝ) : Split k × Bool → ℝ :=
  fun x => (1 / 2 ^ k) * (if x.2 then p else 1 - p)

end MultidimBFM


