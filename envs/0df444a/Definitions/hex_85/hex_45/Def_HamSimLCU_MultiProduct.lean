-- Prove2me | Definitions.hex_85.hex_45.Def_HamSimLCU_MultiProduct
-- name    : HamSimLCU_MultiProduct
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:40.397741+00:00
-- url     : https://prove2.me/theorems/8545eb88-64ff-5a9e-ba6c-e10637b20059
-- title:
--   Multi-product formulas: Definition 1's nodes and coefficients (17), the order-condition solution of (19), $\kappa$, $\eta$ and $E_k$
-- statement:
--   Indices are $0$-based: the paper's $q=1,\dots,k+1$ is $q\in\{0,\dots,k\}$.
--
--   * **Definition 1** (p. 5): nodes $\ell_q=q$ for $q\le k$ and $\ell_{k+1}=L=e^{\gamma(k+1)}$ (Eq. (16)); the parameters are admissible when $L$ is a natural number different from $1,\dots,k$ (the nodes are distinct, p. 4).
--   * Coefficients (17): $C_q=\frac{q^2}{q^2-e^{2\gamma(k+1)}}\prod_{j\le k,\,j\ne q}\frac{q^2}{q^2-j^2}$ for $q\le k$ and $C_{k+1}=\prod_{j=1}^k\frac{e^{2\gamma(k+1)}}{e^{2\gamma(k+1)}-j^2}$, as functions of real $\gamma$.
--   * The solution of the order conditions (19) ($\sum_qC_q=1$, $\sum_qC_q\ell_q^{-2j}=0$ for $j=\chi,\dots,k+\chi-1$): $C^{(\chi)}_q=w_q/\sum_pw_p$ with $w_q=\ell_q^{2\chi}/\prod_{j\ne q}(\ell_q^{-2}-\ell_j^{-2})$. For $\chi=1$ and the nodes (16) it equals (17).
--   * $M(t)=\sum_qC_qS(t/\ell_q)^{\ell_q}$ (Eqs. (12), (15)).
--   * $\Sigma_+=\sum_{C_q>0}C_q$, $\Sigma_-=\sum_{C_q<0}|C_q|$, $\kappa=\Sigma_+/\Sigma_-$ (Theorem 3).
--   * $\eta=\sup_{x\in[0,1)}x^2/((1+x)^{1+x}(1-x)^{1-x})$ (Eq. (21)).
--   * $N(\lambda)=\sum_qw_qW_q(\lambda)$ and $E(\lambda)\psi=N(\lambda)\psi/\|N(\lambda)\psi\|$; with $w_q=|C_q|$ and $W_q(\lambda)=S_k(\lambda/\ell_q)^{\ell_q}$ this is Eq. (53) (p. 11).
--
--   **Formalization Note** $\kappa$ uses Lean's $x/0=0$, so $\kappa=0$ when no coefficient is negative; every statement that uses $\kappa$ says what happens then. $E(\lambda)\psi=0$ when $N(\lambda)\psi=0$; Lemma 10 excludes this through its conclusion.
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Eqs. (12)-(13) (p. 4), Definition 1 (p. 5), Eqs. (19), (21) (p. 6), Theorem 3 (p. 3), Eq. (53) (p. 11)

import Mathlib
import Definitions.hex_fd.hex_f4.Def_HamSimLCU_Basic

/-!
# Multi-product formulas: Definition 1, the coefficients (17) and (19), `κ`, `η` and `E_k`

Childs, Wiebe, arXiv:1202.5822v1: multi-product formulas (Eqs. (12)-(13), p. 4), Definition 1
(Eqs. (15)-(17), p. 5), the order conditions (19) (p. 6), `η` (Eq. (21), p. 6), `κ` (Theorem 3, p. 3)
and the subtraction-error map `E_k` (Eq. (53), p. 11).

Indices are 0-based: the paper's `q = 1, …, k+1` is `q : Fin (k+1)` with paper index `q.val + 1`.

* `nodes k L q = ℓ_q`: `ℓ_q = q` for the paper's `q ≤ k` and `ℓ_{k+1} = L`, where `L = e^{γ(k+1)}`
  (Eq. (16)). `Def1Param k γ L` says `e^{γ(k+1)} = L` is a natural number different from
  `1, …, k` (the nodes must be distinct, p. 4; otherwise (17) divides by zero).
* `coeff17 k γ q = C_q` of Eq. (17), written with the real number `e^{2γ(k+1)}`:
  `C_q = q²/(q² − e^{2γ(k+1)}) ∏_{j ≤ k, j ≠ q} q²/(q² − j²)` for `q ≤ k` and
  `C_{k+1} = ∏_{j=1}^{k} e^{2γ(k+1)}/(e^{2γ(k+1)} − j²)`.
* `coeffCorr χ ℓ q`: the unique solution of the order conditions (19)
  (`∑_q C_q = 1`, `∑_q C_q ℓ_q^{−2j} = 0` for `j = χ, …, k+χ−1`), namely
  `C_q = w_q / ∑_p w_p` with `w_q = ℓ_q^{2χ} / ∏_{j ≠ q} (ℓ_q^{−2} − ℓ_j^{−2})`. For `χ = 1` and the nodes
  of Definition 1 it coincides with (17).
* `mpf S ℓ C t = ∑_q C_q S(t/ℓ_q)^{ℓ_q}` (Eqs. (12), (15)); `mpfUnitaries H χ ℓ λ q = S_χ(λ/ℓ_q)^{ℓ_q}`
  with Suzuki's `S_χ`.
* `sigmaPlus C = ∑_{C_q > 0} C_q`, `sigmaMinus C = ∑_{C_q < 0} |C_q|`, `kappa C = Σ₊/Σ₋`
  (Theorem 3; Lean's `x/0 = 0` gives `κ = 0` when no coefficient is negative).
* `etaFun x = x²/((1+x)^{1+x}(1−x)^{1−x})` and `eta = sup_{x ∈ [0,1)} etaFun x` (Eq. (21)).
* `nOp w W λ = ∑_q w_q W(λ)_q` and `Ek w W λ ψ = nOp ψ / ‖nOp ψ‖` (Eq. (53) with `w_q = |C_q|`).
-/

namespace HamSimLCU

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nodes `ℓ_q` of Definition 1 (Eq. (16)): `ℓ_q = q` for the paper's `q ≤ k`, `ℓ_{k+1} = L`.
Index `q : Fin (k+1)` is the paper's `q.val + 1`. -/
def nodes (k L : ℕ) (q : Fin (k + 1)) : ℕ := if q.val < k then q.val + 1 else L

/-- The parameters of Definition 1: `L = e^{γ(k+1)}` is a natural number and it differs from the
nodes `1, …, k` (the `ℓ_q` are distinct natural numbers, p. 4), i.e. `k < L`. -/
def Def1Param (k : ℕ) (γ : ℝ) (L : ℕ) : Prop :=
  Real.exp (γ * ((k : ℝ) + 1)) = (L : ℝ) ∧ k < L

/-- The coefficients `C_q` of Eq. (17), as functions of the real parameter `γ`
(`e^{2γ(k+1)}` is `Real.exp (2γ(k+1))`). -/
noncomputable def coeff17 (k : ℕ) (γ : ℝ) (q : Fin (k + 1)) : ℝ :=
  let E : ℝ := Real.exp (2 * γ * ((k : ℝ) + 1))
  if q.val < k then
    let Q : ℝ := (q.val : ℝ) + 1
    Q ^ 2 / (Q ^ 2 - E) *
      ∏ j ∈ (Finset.Icc 1 k).erase (q.val + 1), Q ^ 2 / (Q ^ 2 - (j : ℝ) ^ 2)
  else
    ∏ j ∈ Finset.Icc 1 k, E / (E - (j : ℝ) ^ 2)

/-- The solution of the order conditions (19) for distinct positive nodes `ℓ` and `χ ≥ 1`:
`C_q = w_q / ∑_p w_p` with `w_q = ℓ_q^{2χ} / ∏_{j ≠ q} (ℓ_q^{−2} − ℓ_j^{−2})`. -/
noncomputable def coeffCorr {k : ℕ} (χ : ℕ) (ℓ : Fin (k + 1) → ℕ) (q : Fin (k + 1)) : ℝ :=
  let w : Fin (k + 1) → ℝ := fun p =>
    ((ℓ p : ℝ) ^ (2 * χ)) /
      ∏ j ∈ Finset.univ.erase p, (((ℓ p : ℝ) ^ 2)⁻¹ - ((ℓ j : ℝ) ^ 2)⁻¹)
  w q / ∑ p, w p

/-- A multi-product formula `M(t) = ∑_q C_q S(t/ℓ_q)^{ℓ_q}` (Eqs. (12), (15)). -/
noncomputable def mpf {k : ℕ} (S : ℝ → Matrix ι ι ℂ) (ℓ : Fin (k + 1) → ℕ) (C : Fin (k + 1) → ℝ)
    (t : ℝ) : Matrix ι ι ℂ :=
  ∑ q, (C q : ℂ) • (S (t / (ℓ q : ℝ))) ^ (ℓ q)

/-- The unitaries `W_q(λ) = S_χ(λ/ℓ_q)^{ℓ_q}` combined by a multi-product formula built on Suzuki's
`S_χ`. -/
noncomputable def mpfUnitaries {m k : ℕ} (H : Fin m → Matrix ι ι ℂ) (χ : ℕ) (ℓ : Fin (k + 1) → ℕ)
    (lam : ℝ) (q : Fin (k + 1)) : Matrix ι ι ℂ :=
  (suzukiOp H χ (lam / (ℓ q : ℝ))) ^ (ℓ q)

/-- `Σ₊ = ∑_{q : C_q > 0} C_q`. -/
noncomputable def sigmaPlus {k : ℕ} (C : Fin (k + 1) → ℝ) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q => 0 < C q), C q

/-- `Σ₋ = ∑_{q : C_q < 0} |C_q|`. -/
noncomputable def sigmaMinus {k : ℕ} (C : Fin (k + 1) → ℝ) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q => C q < 0), |C q|

/-- `κ = Σ₊ / Σ₋` (Theorem 3, p. 3). -/
noncomputable def kappa {k : ℕ} (C : Fin (k + 1) → ℝ) : ℝ := sigmaPlus C / sigmaMinus C

/-- The function `λ ↦ λ²/((1+λ)^{1+λ}(1−λ)^{1−λ})` of Eq. (21). -/
noncomputable def etaFun (x : ℝ) : ℝ := x ^ 2 / ((1 + x) ^ (1 + x) * (1 - x) ^ (1 - x))

/-- `η = max_{λ ∈ [0,1)} λ²/((1+λ)^{1+λ}(1−λ)^{1−λ})` (Eq. (21)), as the supremum over `[0, 1)`. -/
noncomputable def eta : ℝ := sSup (etaFun '' Set.Ico 0 1)

/-- `N(λ) = ∑_q w_q W(λ)_q`; with `w_q = |C_q|` and `W(λ)_q = S_k(λ/ℓ_q)^{ℓ_q}` this is the numerator
of Eq. (53). -/
noncomputable def nOp {k : ℕ} (w : Fin (k + 1) → ℝ) (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ)
    (lam : ℝ) : Matrix ι ι ℂ :=
  ∑ q, (w q : ℂ) • W lam q

/-- The subtraction-error map (Eq. (53)): `E(λ) ψ = N(λ) ψ / ‖N(λ) ψ‖`. -/
noncomputable def Ek {k : ℕ} (w : Fin (k + 1) → ℝ) (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ)
    (lam : ℝ) (ψ : ι → ℂ) : ι → ℂ :=
  ((vnorm (nOp w W lam *ᵥ ψ) : ℂ)⁻¹) • (nOp w W lam *ᵥ ψ)

end HamSimLCU


