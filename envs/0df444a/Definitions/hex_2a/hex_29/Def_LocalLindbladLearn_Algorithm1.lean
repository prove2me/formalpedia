-- Prove2me | Definitions.hex_2a.hex_29.Def_LocalLindbladLearn_Algorithm1
-- name    : LocalLindbladLearn_Algorithm1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:29.052576+00:00
-- url     : https://prove2.me/theorems/2a29d87c-a8a7-5712-90a3-e321ccd1503b
-- title:
--   Algorithm 1: PTM generator learning by shadow process tomography
-- statement:
--   Algorithm 1 (p. 22) with inputs $n,k,\varepsilon,\delta,\Lambda$ and constant $C$:
--
--   1. $T=1/(2k\Lambda)$, $q=\lceil\log_2(2k\Lambda/\varepsilon)\rceil$, Chebyshev–Lobatto nodes $t_j=\frac T2(1-\cos\frac{j\pi}{q})$ and endpoint weights $\ell'_j(0)$ (the published `chebNode`, `lagDeriv0`);
--   2. $N=\big\lceil C\,3^{2k}k^2\Lambda^2q^4/\varepsilon^2\cdot(k\log_2 n+\log_2(2/\delta))\big\rceil$ records at each node $t_1,\dots,t_q$ (none at $t_0=0$), all independent, each with the shadow record law at its node;
--   3. output, for $(v,w)\in\mathcal T_k$,
--   $$\hat L_{vw}=\ell'_0(0)\,\mathbf 1[v=w]+\sum_{j=1}^q\ell'_j(0)\,\bar R_{vw}(t_j),\qquad \bar R_{vw}(t_j)=\frac1N\sum_{m=1}^N\hat R_{vw}(t_j,m)\quad\text{(Eq. (9))}.$$
--
--   The module defines the data set and its law, probabilities and expectations over it, the output $\hat L$, the experiment count $qN$, the total evolution time $N\sum_{j=1}^q t_j$, and the classical operation count: $n$ operations per stored record (Stage 1) and, for each $(v,w)\in\mathcal T_k$, $\mathrm{wt}(v)+\mathrm{wt}(w)+1$ operations per record plus $2q+1$ for the averages and the endpoint combination (Stage 2), following the proof of Theorem 3.7 (p. 27).
--
--   **Formalization Note** The paper's "sufficiently large constant $C$" is a parameter; the theorems quantify one absolute constant. The cost is a unit-cost count of the algorithm's loops; the paper fixes no machine model.
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Algorithm 1, p. 22 (PDF 24); Section 3.1, p. 19 (PDF 21); proof of Theorem 3.7, pp. 25–27 (PDF 27–29)

import Mathlib
import Definitions.hex_63.hex_d7.Def_LocalLindbladLearn_Shadow
import Definitions.hex_66.hex_b1.Def_ArbLindbladLearn_lagDeriv0

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

/-!
# Algorithm 1: learning the PTM generator by shadow process tomography

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, Algorithm 1 (p. 22, PDF 24), Section 3.1 (Chebyshev–Lobatto nodes,
p. 19, PDF 21) and the proof of Theorem 3.7 (pp. 25–27, PDF 27–29).

The Chebyshev–Lobatto nodes `t_j = (T/2)(1 − cos(jπ/q))` and the endpoint weights `ℓ'_j(0)` are
the published `ArbLindbladLearn.chebNode q T j` and `ArbLindbladLearn.lagDeriv0 q T j`.
-/

noncomputable section

namespace LocalLindbladLearn

open LindbladTolerant.Testing ArbLindbladLearn

/-- Algorithm 1, line 1: the maximal evolution time `T = 1/(2kΛ)`. -/
def alg1T (k : ℕ) (Λ : ℝ) : ℝ := 1 / (2 * k * Λ)

/-- Algorithm 1, line 1 (and Lemma 3.2): the number of nonzero nodes
`q = ⌈log₂(2kΛ/ε)⌉` (`log` is base 2, Section 2.1). -/
def alg1q (k : ℕ) (Λ ε : ℝ) : ℕ := ⌈Real.logb 2 (2 * k * Λ / ε)⌉₊

/-- Algorithm 1, line 3: the number of records per node
`N = ⌈C · 3^{2k} k² Λ² q⁴ / ε² · (k log₂ n + log₂(2/δ))⌉` for the constant `C`.

**Formalization Note** The paper's "for a sufficiently large constant `C`" is a parameter here;
the theorems quantify it existentially (one absolute constant). `N` is rounded up to an
integer. -/
def alg1N (C : ℝ) (n k : ℕ) (Λ ε δ : ℝ) (q : ℕ) : ℕ :=
  ⌈C * (3 : ℝ) ^ (2 * k) * (k : ℝ) ^ 2 * Λ ^ 2 * (q : ℝ) ^ 4 / ε ^ 2 *
      ((k : ℝ) * Real.logb 2 n + Real.logb 2 (2 / δ))⌉₊

/-- The full shadow data set of Algorithm 1 (lines 4–11): `N` records `s_{j,m}` at each node
`t_j`, `j = 1, …, q` (index `j : Fin q` stands for node `j + 1`; no experiment at `t₀ = 0`). -/
abbrev Alg1Data (n q N : ℕ) := Fin q → Fin N → ShadowRecord n

/-- The law of the data set: the `qN` records are independent, the record `s_{j,m}` having the
single-experiment law `recordProb ℒ t_j` at node `t_j = chebNode q T j`. -/
def alg1DataProb {n : ℕ} (ℒ : Super (Qubits n) (Qubits n)) (q : ℕ) (T : ℝ) (N : ℕ)
    (D : Alg1Data n q N) : ℝ :=
  ∏ j : Fin q, ∏ m : Fin N, recordProb ℒ (chebNode q T (j.1 + 1)) (D j m)

/-- The probability of an event about the data set of Algorithm 1. -/
def alg1Pr {n : ℕ} (ℒ : Super (Qubits n) (Qubits n)) (q : ℕ) (T : ℝ) (N : ℕ)
    (E : Alg1Data n q N → Prop) : ℝ := by
  classical
  exact ∑ D : Alg1Data n q N, if E D then alg1DataProb ℒ q T N D else 0

/-- The expectation of a real function of the data set of Algorithm 1. -/
def alg1Expect {n : ℕ} (ℒ : Super (Qubits n) (Qubits n)) (q : ℕ) (T : ℝ) (N : ℕ)
    (f : Alg1Data n q N → ℝ) : ℝ :=
  ∑ D : Alg1Data n q N, alg1DataProb ℒ q T N D * f D

/-- The output of Algorithm 1 (Eq. (9), line 18, p. 22):
`L̂_vw = ℓ'_0(0) 1[v = w] + Σ_{j=1}^q ℓ'_j(0) R̄_vw(t_j)`, with the empirical averages
`R̄_vw(t_j) = (1/N) Σ_{m=1}^N R̂_vw(t_j, m)` (line 16) of the single-shot estimators of Eq. (8). -/
def alg1Estimate {n q N : ℕ} (T : ℝ) (D : Alg1Data n q N) (v w : Pauli n) : ℝ :=
  lagDeriv0 q T 0 * (if v = w then 1 else 0) +
    ∑ j : Fin q, lagDeriv0 q T (j.1 + 1) *
      ((1 / (N : ℝ)) * ∑ m : Fin N, Rhat v w (D j m))

/-- The experiment count of Algorithm 1: one experiment per raw record, `qN`. -/
def alg1Experiments (q N : ℕ) : ℕ := q * N

/-- The total evolution time of Algorithm 1: `N Σ_{j=1}^q t_j`. -/
def alg1TotalTime (q : ℕ) (T : ℝ) (N : ℕ) : ℝ :=
  ∑ j : Fin q, (N : ℝ) * chebNode q T (j.1 + 1)

/-- The classical operation count of Algorithm 1, following its loops (proof of Theorem 3.7,
p. 27): Stage 1 generates and stores `qN` records of `n` qubits (`n` operations each); Stage 2,
for each target entry `(v, w) ∈ 𝒯_k`, evaluates the single-shot estimator on each of the `qN`
records at a cost of `wt(v) + wt(w) + 1` operations (it reads only the qubits of `supp(v)` and
`supp(w)`), forms the `q` averages and the endpoint combination of `q + 1` terms.

**Formalization Note** Unit cost per arithmetic operation, record read and stored qubit, as the
proof of Theorem 3.7 counts; the paper fixes no machine model. -/
def alg1Cost (n k q N : ℕ) : ℕ :=
  n * (q * N) +
    ∑ p ∈ Tk n k, (q * N * (weight p.1 + weight p.2 + 1) + q + (q + 1))

end LocalLindbladLearn


