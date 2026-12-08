-- Prove2me | Definitions.hex_fd.hex_f4.Def_HamSimLCU_Basic
-- name    : HamSimLCU_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:11.560119+00:00
-- url     : https://prove2.me/theorems/fdf4fb6d-d680-54ae-9632-422aea585537
-- title:
--   Hamiltonian model, $U(t)=e^{-iHt}$, symmetric product formulas of order $2\chi$, Suzuki's $S_\chi$ and the Taylor remainder $R_\ell$
-- statement:
--   Operators are complex square matrices indexed by a finite type $\iota$ (an $n$-qubit system is $\iota=\mathrm{Fin}(2^n)$). $\|\cdot\|$ is the operator 2-norm and $\|\psi\|=(\sum_i|\psi_i|^2)^{1/2}$ (published `SparseHamSim.opNorm`, `IsUnitVec`).
--
--   * $U(t)=e^{-iHt}$ with $H=\sum_{j=1}^mH_j$ (p. 4); the family satisfies the standing assumption of Theorem 1 (p. 1) when every $H_j$ is Hermitian with $\|H_j\|\le h$.
--   * A product formula is a gate list $g=[(j_1,a_1),\dots,(j_L,a_L)]$ with $S_g(\lambda)=e^{-ia_1\lambda H_{j_1}}\cdots e^{-ia_L\lambda H_{j_L}}$. It is **symmetric** if $S_g(\lambda)S_g(-\lambda)=1$ for all real $\lambda$, and it has **order $2\chi$** if $\|S_g(\lambda)-U(\lambda)\|\le c|\lambda|^{2\chi+1}$ for $|\lambda|<\lambda_0$, some $c,\lambda_0>0$ (Definition 1, p. 5).
--   * $S_\chi(s)$ is Suzuki's formula (Eq. (11), p. 4), the ordered product of the published gate list `SparseHamSim.suzuki m χ s`.
--   * For a matrix-valued $F(t)$, $R_\ell(F)(t)=F(t)-\sum_{p=0}^{\ell}F^{(p)}(0)t^p/p!$ (p. 8), derivatives entrywise.
--
--   **Formalization Note** The Taylor coefficients are entrywise iterated derivatives at $0$; for the entire functions used here (products of exponentials) they are the coefficients of the power series.
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Theorem 1 (p. 1), Eq. (11) and U(t) (p. 4), Definition 1 (p. 5), R_ℓ (p. 8)

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_e8.hex_e3.Def_SparseHamSim_ProductFormula

/-!
# Hamiltonian model, product formulas and Taylor remainders

Childs, Wiebe, *Hamiltonian Simulation Using Linear Combinations of Unitary Operations*,
arXiv:1202.5822v1: the Hamiltonian model of Theorem 1 (p. 1), `U(t) = e^{−iHt}` (p. 4), symmetric
product formulas of order `2χ` (Definition 1, p. 5), Suzuki's formulas (Eq. (11), p. 4) and the
Taylor remainder `R_ℓ` (p. 8).

Operators on the system are complex square matrices indexed by a finite type `ι` (an `n`-qubit
system is `ι = Fin (2^n)`). The published `SparseHamSim` definitions are reused:
`SparseHamSim.opNorm` (operator 2-norm), `SparseHamSim.IsUnitVec` (unit vectors),
`SparseHamSim.evol H t = e^{−iHt}`, `SparseHamSim.pfUnitary H L` (the ordered product
`e^{−iH_{j_1}t_1} ⋯ e^{−iH_{j_L}t_L}` of a gate list `L`, leftmost factor first) and
`SparseHamSim.suzuki m χ s` (the gate list of Suzuki's order-`2χ` formula at time `s`; its
`χ = 1` member is `S_1(s) = ∏_{j=1}^m e^{−iH_j s/2} ∏_{j=m}^{1} e^{−iH_j s/2}` and the recursion is
Eq. (11) with `s_{χ−1} = (4 − 4^{1/(2χ−1)})^{−1}`).

* `vnorm ψ = (∑ᵢ |ψᵢ|²)^{1/2}`, the Euclidean norm of a state vector.
* `evolU H t = e^{−iHt}` for `H = ∑_j H_j`.
* `IsHamFamily H h`: every `H_j` is Hermitian with `‖H_j‖ ≤ h`.
* `pfOp H g λ = ∏_l e^{−i a_l λ H_{j_l}}` for a gate list `g = [(j_l, a_l)]` (a product formula);
  `IsSymmetricPF H g` means `S(λ) S(−λ) = 1` for all real `λ`; `HasOrder H g χ` means
  `‖S(λ) − U(λ)‖ ∈ O(λ^{2χ+1})` as `λ → 0`.
* `suzukiOp H χ s = S_χ(s)`, Suzuki's formula as an operator.
* `taylorPoly F ℓ t = ∑_{p=0}^{ℓ} F^{(p)}(0) t^p / p!` and `taylorRemainder F ℓ t = F(t) − taylorPoly F ℓ t`
  (`R_ℓ(F)`), for a matrix-valued function of a real variable, derivatives taken entrywise.
-/

namespace HamSimLCU

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean norm `‖ψ‖ = (∑ᵢ |ψᵢ|²)^{1/2}` of a vector of `ℂ^ι`. -/
noncomputable def vnorm (ψ : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖ψ i‖ ^ 2)

/-- `U(t) = e^{−iHt}` for `H = ∑_{j=1}^m H_j` (p. 4). -/
noncomputable def evolU {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  SparseHamSim.evol (∑ j, H j) t

/-- The standing assumption of Theorem 1 (p. 1): every term `H_j` is Hermitian and
`‖H_j‖ ≤ h` (operator 2-norm). -/
def IsHamFamily {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (h : ℝ) : Prop :=
  ∀ j, (H j).IsHermitian ∧ SparseHamSim.opNorm (H j) ≤ h

/-- The product formula of a gate list `g = [(j_1, a_1), …, (j_L, a_L)]` at time `λ`:
`S(λ) = e^{−i a_1 λ H_{j_1}} ⋯ e^{−i a_L λ H_{j_L}}`. -/
noncomputable def pfOp {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (g : List (Fin m × ℝ)) (lam : ℝ) :
    Matrix ι ι ℂ :=
  SparseHamSim.pfUnitary H (g.map fun p => (p.1, p.2 * lam))

/-- A symmetric product formula (Definition 1, p. 5): `S(λ) S(−λ) = 1` for every real `λ`. -/
def IsSymmetricPF {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (g : List (Fin m × ℝ)) : Prop :=
  ∀ lam : ℝ, pfOp H g lam * pfOp H g (-lam) = 1

/-- `‖S(λ) − U(λ)‖ ∈ O(λ^{2χ+1})` as `λ → 0` (Definition 1, p. 5): there are `c, λ₀ > 0` with
`‖S(λ) − U(λ)‖ ≤ c |λ|^{2χ+1}` whenever `|λ| < λ₀`. -/
def HasOrder {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (g : List (Fin m × ℝ)) (χ : ℕ) : Prop :=
  ∃ c lam0 : ℝ, 0 < c ∧ 0 < lam0 ∧ ∀ lam : ℝ, |lam| < lam0 →
    SparseHamSim.opNorm (pfOp H g lam - evolU H lam) ≤ c * |lam| ^ (2 * χ + 1)

/-- Suzuki's order-`2χ` formula `S_χ(s)` (Eq. (11), p. 4) as an operator: the ordered product of
the published gate list `SparseHamSim.suzuki m χ s` (`2m·5^{χ−1}` exponentials). -/
noncomputable def suzukiOp {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (χ : ℕ) (s : ℝ) : Matrix ι ι ℂ :=
  SparseHamSim.pfUnitary H (SparseHamSim.suzuki m χ s)

/-- The `p`-th Taylor coefficient `F^{(p)}(0)` of a matrix-valued function of a real variable,
derivatives taken entrywise. -/
noncomputable def taylorCoeff (F : ℝ → Matrix ι ι ℂ) (p : ℕ) : Matrix ι ι ℂ :=
  fun a b => iteratedDeriv p (fun t : ℝ => F t a b) 0

/-- The Taylor polynomial of order `ℓ` at `0`: `∑_{p=0}^{ℓ} F^{(p)}(0) t^p / p!`. -/
noncomputable def taylorPoly (F : ℝ → Matrix ι ι ℂ) (ℓ : ℕ) (t : ℝ) : Matrix ι ι ℂ :=
  ∑ p ∈ Finset.range (ℓ + 1), ((t ^ p / (Nat.factorial p : ℝ) : ℝ) : ℂ) • taylorCoeff F p

/-- The remainder `R_ℓ(F)(t) = F(t) − ∑_{p=0}^{ℓ} F^{(p)}(0) t^p / p!` of the Taylor series of `F`
truncated at order `ℓ` (p. 8). -/
noncomputable def taylorRemainder (F : ℝ → Matrix ι ι ℂ) (ℓ : ℕ) (t : ℝ) : Matrix ι ι ℂ :=
  F t - taylorPoly F ℓ t

end HamSimLCU


