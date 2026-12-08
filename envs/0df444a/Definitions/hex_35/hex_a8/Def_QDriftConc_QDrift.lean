-- Prove2me | Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift
-- name    : QDriftConc_QDrift
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:56.497317+00:00
-- url     : https://prove2.me/theorems/35a8484f-7f1b-5258-ab7f-bf5d7787879a
-- title:
--   The qDRIFT protocol (Algorithm 0.1, Eq. (4)): weights $p_j=\|h_j\|/\lambda$, gates $e^{-i(t/N)(\lambda/\|h_j\|)h_j}$, the i.i.d. law on runs and its probabilities and expectations
-- statement:
--   Let $h_j$ ($j\in\iota$, a finite index set; the paper's $j=1,\dots,L$) be $d\times d$ complex matrices, $H=\sum_jh_j$ and $\lambda=\sum_j\|h_j\|$. For a time $t$ and a number of steps $N$:
--
--   * $p_j=\|h_j\|/\lambda$ and the qDRIFT gate $V_j=\exp\!\big(-i\tfrac tN X_j\big)$ with $X_j=\tfrac{\lambda}{\|h_j\|}h_j$ (Eq. (4)).
--   * A run is $\omega=(j_1,\dots,j_N)\in\iota^N$, of probability $\prod_kp_{j_k}$ (the $N$ draws are i.i.d.), with output $V_\omega=V_{j_N}\cdots V_{j_1}$ and channel $\mathcal V_\omega=\mathcal V_{j_N}\circ\cdots\circ\mathcal V_{j_1}$.
--   * $\Pr[S]=\sum_{\omega\in S}\prod_kp_{j_k}$ and $\mathbb E[f]=\sum_\omega\prod_kp_{j_k}\,f(\omega)$ (real or $[0,\infty]$-valued $f$); $\mathbb E[V_N\cdots V_1]=\sum_\omega\prod_kp_{j_k}V_\omega$ and $\mathbb EV=\sum_jp_jV_j$.
--
--   **Formalization Note** These weights form a probability distribution when $\lambda>0$, which every theorem assumes. A term with $h_j=0$ gets $p_j=0$ and is never drawn (its gate, with Lean's $\lambda/0=0$, is never used).
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, p. 2, Algorithm 0.1, Eq. (4)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal

noncomputable section

namespace QDriftConc

/-!
# The qDRIFT protocol (Algorithm 0.1, Eq. (4)) and its i.i.d. law

Chen, Huang, Kueng, Tropp, *Concentration for random product formulas*, arXiv:2008.11751v4,
p. 2 (Algorithm 0.1, Eq. (4)).

Inputs: Hermitian terms `h_j` (`j ∈ ι`, a finite index set; the paper's `j = 1, …, L`) on
`ℂ^d`, `H = Σ_j h_j`, the interaction strength `λ = Σ_j ‖h_j‖` (operator norm), the time `t`
and the number of steps `N`. Each step draws `j` with probability `p_j = ‖h_j‖/λ` and applies
`V = exp(−i (t/N) X_j)` with `X_j = (λ/‖h_j‖) h_j`. The steps are i.i.d.: a run is a sequence
`ω = (j_1, …, j_N) ∈ ι^N` (`ω : Fin N → ι`, `ω 0` is the first step) of probability
`Π_k p_{j_k}`, and its output is `V_ω = V_{j_N} ⋯ V_{j_1}`. Probabilities and expectations over
the `N` independent draws are the corresponding finite sums. The law is a probability
distribution when `λ > 0` (every theorem assumes it); a term with `h_j = 0` has `p_j = 0` and is
never drawn (its gate, with `λ/0 = 0` in Lean, is irrelevant).
-/

open QDriftCompiler

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The Hamiltonian `H = Σ_j h_j`. -/
def hamiltonian (h : ι → Op d) : Op d := ∑ j, h j

/-- The interaction strength `λ = Σ_j ‖h_j‖` (operator norm). -/
def lam (h : ι → Op d) : ℝ := ∑ j, opNorm (h j)

/-- The importance-sampling probability `p_j = ‖h_j‖/λ`. -/
def qdriftWeight (h : ι → Op d) (j : ι) : ℝ := opNorm (h j) / lam h

/-- The qDRIFT gate of term `j` (Eq. (4)): `V_j = exp(−i (t/N) X_j)`, `X_j = (λ/‖h_j‖) h_j`. -/
def qdriftGate (h : ι → Op d) (t : ℝ) (N : ℕ) (j : ι) : Op d :=
  hamEvol (((lam h / opNorm (h j) : ℝ) : ℂ) • h j) (t / N)

/-- The probability `Π_{k=1}^N p_{j_k}` of the run `ω = (j_1, …, j_N)`. -/
def qdriftSeqProb {N : ℕ} (h : ι → Op d) (ω : Fin N → ι) : ℝ := ∏ k, qdriftWeight h (ω k)

/-- The random product formula `V^{(N)} = V_N ⋯ V_1` of the run `ω`. -/
def qdriftProduct (h : ι → Op d) (t : ℝ) (N : ℕ) (ω : Fin N → ι) : Op d :=
  prodRev fun k => qdriftGate h t N (ω k)

/-- The unitary channel `𝒱_ω = 𝒱_N ∘ ⋯ ∘ 𝒱_1` of the run `ω`, `𝒱_k(X) = V_k X V_k†`. -/
def qdriftChannelProduct (h : ι → Op d) (t : ℝ) (N : ℕ) (ω : Fin N → ι) : SuperOp d :=
  compRev fun k => unitaryChannel (qdriftGate h t N (ω k))

/-- `Pr[ω ∈ S]` for `N` i.i.d. qDRIFT steps. -/
def qdriftProb (h : ι → Op d) (N : ℕ) (S : Set (Fin N → ι)) : ℝ := by
  classical
  exact ∑ ω, if ω ∈ S then qdriftSeqProb h ω else 0

/-- `E[f(ω)]` for a real function of `N` i.i.d. qDRIFT steps. -/
def qdriftExp (h : ι → Op d) (N : ℕ) (f : (Fin N → ι) → ℝ) : ℝ :=
  ∑ ω, qdriftSeqProb h ω * f ω

/-- `E[f(ω)]` for an `ℝ≥0∞`-valued function of `N` i.i.d. qDRIFT steps. -/
def qdriftExpE (h : ι → Op d) (N : ℕ) (f : (Fin N → ι) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ ω, ENNReal.ofReal (qdriftSeqProb h ω) * f ω

/-- `E[V_N ⋯ V_1]`, the expected product over `N` i.i.d. qDRIFT steps. -/
def qdriftMean (h : ι → Op d) (t : ℝ) (N : ℕ) : Op d :=
  ∑ ω : Fin N → ι, (qdriftSeqProb h ω : ℂ) • qdriftProduct h t N ω

/-- `EV = Σ_j p_j V_j`, the expectation of one qDRIFT step. -/
def qdriftStepMean (h : ι → Op d) (t : ℝ) (N : ℕ) : Op d :=
  ∑ j, (qdriftWeight h j : ℂ) • qdriftGate h t N j

end QDriftConc


