-- Prove2me | Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain
-- name    : InterferenceDecision_FiniteChain
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:34.02396+00:00
-- url     : https://prove2.me/theorems/ce9e4b17-5503-5791-8c88-3885da0895f0
-- title:
--   Finite Markov chains: stochastic and irreducible matrices, invariant distributions, Cesàro sums
-- statement:
--   On a finite state space $S$: $P$ is **stochastic** if $P(x,x')\ge0$ and $\sum_{x'}P(x,x')=1$; **irreducible** if for all $x,x'$ some power has $P^n(x,x')>0$; $\varphi$ is an **invariant distribution** if it is a probability vector with $\varphi(x')=\sum_x\varphi(x)P(x,x')$. `stationaryDist P` is the unique invariant distribution (Appendix A.1, p. 44).
--
--   A real sequence $D$ has **Cesàro sum** $s$ if the averages $\frac1{n+1}\sum_{m=0}^{n}\sum_{j<m}D_j$ of its partial sums converge to $s$; a convergent series has its sum as Cesàro sum.
--
--   **Formalization Note.** For an irreducible stochastic matrix on a finite set the invariant distribution exists and is unique; the default value $0$ (when it is not unique) is never reached by a statement, since every statement assumes irreducibility. These general objects are defined here rather than reused from the platform: the published finite-chain definitions index states by `Fin p`, while this paper needs chains on $\{0,\dots,K\}\times\{0,1\}$ and on an arbitrary finite $S$.
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Appendix A.1, pp. 43-45

import Mathlib

open Filter Topology Finset

/-!
# Finite discrete-time Markov chains (arXiv:2410.06580v4, Appendix A.1)

Stochastic matrices on a finite state space, irreducibility, the (unique) invariant distribution,
and Cesàro summability of a real sequence.
-/

namespace InterferenceDecision

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `P` is a transition matrix on the finite set `S`: nonnegative entries and unit row sums,
`P x x' = P(X_{i+1} = x' | X_i = x)`. -/
def IsStochastic (P : Matrix S S ℝ) : Prop :=
  (∀ x x', 0 ≤ P x x') ∧ ∀ x, ∑ x', P x x' = 1

/-- `P` is irreducible: every state reaches every state, `∀ x x', ∃ n, Pⁿ(x, x') > 0`
(Appendix A.1, "the transition matrix P(·, ·|z) is irreducible"). -/
def IsIrreducible (P : Matrix S S ℝ) : Prop :=
  ∀ x x', ∃ n : ℕ, 0 < (P ^ n) x x'

/-- `φ` is an invariant (stationary) distribution of `P`: a probability vector with
`φ(x') = ∑_x φ(x) P(x, x')` for every `x'`. -/
def IsStationaryDist (P : Matrix S S ℝ) (φ : S → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x) ∧ ∑ x, φ x = 1 ∧ ∀ x', ∑ x, φ x * P x x' = φ x'

open Classical in
/-- The invariant distribution of `P`: the unique `φ` with `IsStationaryDist P φ`.

**Formalization Note.** For an irreducible stochastic matrix on a finite set (every chain to which
the paper applies it) the invariant distribution exists and is unique; the value `0` when it is not
unique is never used by a statement, since each statement assumes irreducibility. -/
noncomputable def stationaryDist (P : Matrix S S ℝ) : S → ℝ :=
  if h : ∃! φ, IsStationaryDist P φ then h.exists.choose else 0

/-- The sequence `D` has Cesàro sum `s`: the arithmetic means of the partial sums
`s_n = ∑_{j < n} D j` converge to `s`. If the ordinary series `∑ D j` converges, its sum is also its
Cesàro sum. -/
def HasCesaroSum (D : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * ∑ m ∈ range (n + 1), ∑ j ∈ range m, D j) atTop (𝓝 s)

/-- The Cesàro sum of `D` (the limit in `HasCesaroSum`); the statements that use it assert that the
limit exists. -/
noncomputable def cesaroSum (D : ℕ → ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => (1 / ((n : ℝ) + 1)) * ∑ m ∈ range (n + 1), ∑ j ∈ range m, D j)

end InterferenceDecision


