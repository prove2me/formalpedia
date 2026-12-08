-- Prove2me | Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting
-- name    : DeFinettiAnyDist_PureSetting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:32.782333+00:00
-- url     : https://prove2.me/theorems/7c963829-017b-5265-a3eb-0cd0d5e75d65
-- title:
--   Section 4 setting: postselected operator $\Psi^{(k)}_\phi$ (27), $p_j$ (35), $\varepsilon_{nkr}$, the measure $\mu_n$ (52), and the error bound $(n-k+1)^{D-1}e^{-(n-k)(r+1)/n}$
-- statement:
--   For a symmetric pure state $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(\mathcal H)$, $\dim\mathcal H=D$, and $0\le k\le n$ (Section 4.1, p. 13):
--
--   * the postselected operator $\Psi^{(k)}_\phi=(\mathbb 1\otimes\langle\phi|^{\otimes(n-k)})\Psi^{(n)}(\mathbb 1\otimes|\phi\rangle^{\otimes(n-k)})$ (27), contracting the last $n-k$ sites (the same formula defines (110) for $\mathcal H=ABE$);
--   * $p_j=\frac{d_{n-k}}{d_n}\,\binom kj\big/\binom nj\,\binom{D+j-2}{j}$ for $0\le j\le k$ (35);
--   * $\varepsilon_{nkr}=\sum_{j=r+1}^kp_j$, with $\varepsilon_{nkk}=0$ (Theorem 4);
--   * the measure $d\mu_n(\phi)=d_n\langle\phi|^{\otimes n}\Psi^{(n)}|\phi\rangle^{\otimes n}d\phi$ of Corollary 1 (52) and Lemma 5 (78);
--   * the bound $(n-k+1)^{D-1}\exp(-(n-k)(r+1)/n)$ of (4), (41) and (56).
--
--   **Formalization Note** Binomial coefficients are natural-number binomials cast to $\mathbb R$. $\binom{D+j-2}{j}$ uses truncated subtraction: at $D=1$ it is $1$ for $j=0$ and $0$ for $j\ge1$, the correct value. Divisions are real; at $n=0$ only $k=0$ occurs and Lean reads $0/0$ as $0$. The density of $\mu_n$ is $\max(0,\cdot)$ of a real number that is nonnegative for positive semidefinite $\Psi^{(n)}$.
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Eqs. (27), (35), (41), (52), pp. 13-17

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-!
# The symmetric pure-state setting of Section 4

arXiv:2609.40343v1, Section 4.1-4.2, pp. 13-17, Eqs. (27), (35), (52).

* `Ψ^{(k)}_φ = (𝟙 ⊗ ⟨φ|^{⊗(n-k)}) Ψ^{(n)} (𝟙 ⊗ |φ⟩^{⊗(n-k)})` (Eq. (27), `postsel`), with the
  contraction on the last `n - k` sites.
* `p_j = (d_{n-k}/d_n) · C(k,j)/C(n,j) · C(D+j-2, j)` (Eq. (35), `pCoef`), natural-number
  binomials cast to `ℝ` (`C(D+j-2, j)` with truncated subtraction, which is `1` at `j = 0` and `0`
  at `D = 1`, `j ≥ 1`).
* `ε_{nkr} = Σ_{j=r+1}^{k} p_j` (`epsPure`; the empty sum gives `ε_{nkk} = 0`).
* The measure of Corollary 1, `dμ_n(φ) = d_n ⟨φ|^{⊗n} Ψ^{(n)} |φ⟩^{⊗n} dφ` (Eq. (52), `corMeasure`).
* The error bounds `(n-k+1)^{D-1} exp(-(n-k)(r+1)/n)` (`expBound`).
-/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The unnormalized postselected operator of Eq. (27) (and (110)):
`Ψ^{(k)}_φ = (𝟙 ⊗ ⟨φ|^{⊗(n-k)}) Ψ (𝟙 ⊗ |φ⟩^{⊗(n-k)})`, contracting the last `n - k` sites. -/
def postsel {k n : ℕ} (hk : k ≤ n) (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) (φ : α → ℂ) :
    Matrix (Fin k → α) (Fin k → α) ℂ :=
  Matrix.of fun i j => ∑ x, ∑ y,
    star (vtpow (n - k) φ x) * Ψ ((siteSplit α k n hk).symm (i, x)) ((siteSplit α k n hk).symm (j, y)) *
      vtpow (n - k) φ y

/-- `p_j = (d_{n-k}/d_n) · C(k,j)/C(n,j) · C(D+j-2, j)` (Eq. (35)), `D = dim ℋ`. -/
noncomputable def pCoef (D n k j : ℕ) : ℝ :=
  ((symDim D (n - k) : ℝ) / symDim D n) * ((Nat.choose k j : ℝ) / Nat.choose n j) *
    (Nat.choose (D + j - 2) j : ℝ)

/-- `ε_{nkr} = Σ_{j=r+1}^{k} p_j` (Theorem 4), with `ε_{nkk} = 0`. -/
noncomputable def epsPure (D n k r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc r k, pCoef D n k j

/-- The exponential error bound `(n-k+1)^{D-1} exp(-(n-k)(r+1)/n)` of Eqs. (4), (41), (56)
(real division; at `n = 0` only `k = 0` occurs and the exponent is read as `0`). -/
noncomputable def expBound (D n k r : ℕ) : ℝ :=
  ((n - k + 1 : ℕ) : ℝ) ^ (D - 1) * Real.exp (-(((n - k : ℕ) : ℝ) * ((r : ℝ) + 1) / (n : ℝ)))

/-- The density `φ ↦ d_n ⟨φ|^{⊗n} Ψ |φ⟩^{⊗n}` of Corollary 1 (Eq. (52)). -/
noncomputable def corDensity (n : ℕ) (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) (v : α → ℂ) : ℝ :=
  (symDim (Fintype.card α) n : ℝ) * (star (vtpow n v) ⬝ᵥ (Ψ *ᵥ vtpow n v)).re

/-- The measure `dμ_n(φ) = d_n ⟨φ|^{⊗n} Ψ^{(n)} |φ⟩^{⊗n} dφ` of Eq. (52) (and (78)), for a
reference measure `dφ` on pure states. -/
noncomputable def corMeasure (μφ : Measure (α → ℂ)) (n : ℕ) (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) :
    Measure (α → ℂ) :=
  μφ.withDensity fun v => ENNReal.ofReal (corDensity n Ψ v)

end DeFinettiAnyDist


