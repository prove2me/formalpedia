-- Prove2me | Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures
-- name    : MeasSmoothPA_Bures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:10.924719+00:00
-- url     : https://prove2.me/theorems/eb1e4d9d-bc01-5fb9-8871-079101f5dbb3
-- title:
--   Bures seminorm $\|X\|_\sigma$ (32)-(35), Primal and Dual (41), and the two semidefinite programs of (62)
-- statement:
--   * $\mathcal J_\sigma(X)=\tfrac12(\sigma X+X\sigma)$ (32) on Hermitian $X$.
--   * **Bures seminorm** (34)-(35): $\|X\|_\sigma=\sqrt{\operatorname{Tr}X\mathcal J_\sigma^{-1}(X)}$ if $X\in\operatorname{ran}(\mathcal J_\sigma)$ and $+\infty$ otherwise, with $\mathcal J_\sigma^{-1}$ the inverse on the range; $\|X\|_\sigma\in[0,\infty]$.
--   * **Primal and Dual** (41): $\mathrm{Primal}(\rho,\sigma,\varepsilon)=\inf\{\|R\|_\sigma^2\mid R=R^\dagger,\ \|\rho-R\|_+\le\varepsilon,\ R\le\rho\}$ and $\mathrm{Dual}(\rho,\sigma,\varepsilon)=\sup_{0\le W\le\mathbb 1}\frac{(\operatorname{Tr}(W\rho)-\varepsilon)_+^2}{\operatorname{Tr}W^2\sigma}$ with $a/0=\infty$ for $a>0$ and $0/0=0$.
--   * **The programs of (62)**: $\sup_{B,C,t}\{2\operatorname{Tr}B\rho-2\varepsilon t-\operatorname{Tr}C\sigma\mid B,C\ge0,\ B\le t\mathbb 1,\ \begin{pmatrix}C&B\\B&\mathbb 1\end{pmatrix}\ge0\}$ and $\inf_{Z,T,R}\{\operatorname{Tr}T\mid T\ge0,\ Z\in\mathbb C^{d\times d},\ \operatorname{Re}(Z)=R,\ R\le\rho,\ \operatorname{Tr}(\rho-R)\le\varepsilon,\ \begin{pmatrix}\sigma&Z\\Z^\dagger&T\end{pmatrix}\ge0\}$, $\operatorname{Re}(Z)=\tfrac12(Z+Z^\dagger)$.
--
--   **Formalization Note** $\operatorname{ran}\mathcal J_\sigma$ is the set of $X=\mathcal J_\sigma(Z)$ with $Z$ Hermitian. For such $X$, $\operatorname{Tr}XZ$ does not depend on the Hermitian preimage $Z$ (two preimages differ by an element of $\ker\mathcal J_\sigma$, which is Hilbert–Schmidt orthogonal to $\operatorname{ran}\mathcal J_\sigma$), so a chosen preimage computes $\operatorname{Tr}X\mathcal J_\sigma^{-1}(X)=\operatorname{Tr}\sigma Z^2\ge0$. The squared seminorm is in `ℝ≥0∞`; Primal and Dual are in `ℝ≥0∞`, whose division realizes $a/0=\infty$ ($a>0$) and $0/0=0$. The supremum program is taken over the values truncated at $0$; the point $B=C=0$, $t=0$ is feasible with value $0$, so this does not change it.
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Eqs. (32)-(35), pp. 12-13; Eq. (41), p. 14; Eq. (62), Corollary 7, pp. 18-19

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-!
# The Bures seminorm, Primal and Dual, and the two semidefinite programs of Corollary 7

Regula and Tomamichel, arXiv:2603.04493v5, Eqs. (32)-(35) (pp. 12-13), Eq. (41) (p. 14) and
Eq. (62) (Corollary 7, pp. 18-19).

* `Jop σ Z = 𝒥_σ(Z) = ½(σZ + Zσ)` (32).
* `buresSq σ X = ‖X‖_σ² ∈ [0, ∞]` (34): `Tr X 𝒥_σ^{-1}(X)` if `X ∈ ran 𝒥_σ` (the image of the
  Hermitian operators under `𝒥_σ`), and `+∞` otherwise. The value `Tr X Z` is the same for every
  Hermitian preimage `Z` of `X` (two preimages differ by an element of `ker 𝒥_σ`, which is
  orthogonal to `ran 𝒥_σ` in the Hilbert–Schmidt inner product), so a chosen preimage computes
  `Tr X 𝒥_σ^{-1}(X)`; `Tr 𝒥_σ(Z) Z = Tr σ Z² ≥ 0`.
* `buresNorm σ X = ‖X‖_σ = (‖X‖_σ²)^{1/2}`.
* `primal ρ σ ε = inf{‖R‖_σ² | R = R†, ‖ρ - R‖₊ ≤ ε, R ≤ ρ}` (41), in `[0, ∞]`.
* `dual ρ σ ε = sup_{0 ≤ W ≤ 𝟙} (Tr(Wρ) - ε)₊² / Tr W²σ` (41), with `a/0 = ∞` for `a > 0` and
  `0/0 = 0`, which is exactly division in `ℝ≥0∞`.
* `sdpSup`, `sdpInf`: the two programs of Eq. (62).
-/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `𝒥_σ(Z) = ½(σZ + Zσ)` (32). -/
noncomputable def Jop (σ Z : Matrix d d ℂ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (σ * Z + Z * σ)

open Classical in
/-- The squared Bures seminorm (34): `‖X‖_σ² = Tr X 𝒥_σ^{-1}(X)` if `X = 𝒥_σ(Z)` for a Hermitian
`Z`, and `+∞` otherwise. -/
noncomputable def buresSq (σ X : Matrix d d ℂ) : ℝ≥0∞ :=
  if h : ∃ Z : Matrix d d ℂ, Z.IsHermitian ∧ Jop σ Z = X then
    ENNReal.ofReal (X * h.choose).trace.re
  else ⊤

/-- The Bures seminorm `‖X‖_σ = (‖X‖_σ²)^{1/2} ∈ [0, ∞]` (34). -/
noncomputable def buresNorm (σ X : Matrix d d ℂ) : ℝ≥0∞ :=
  buresSq σ X ^ (1 / 2 : ℝ)

/-- The feasible set of Primal (41): `R = R†`, `‖ρ - R‖₊ ≤ ε`, `R ≤ ρ`. -/
def PrimalFeasible (ρ : Matrix d d ℂ) (ε : ℝ) (R : Matrix d d ℂ) : Prop :=
  R.IsHermitian ∧ plusNorm (ρ - R) ≤ ε ∧ (ρ - R).PosSemidef

/-- `Primal(ρ, σ, ε) = inf{‖R‖_σ² | R = R†, ‖ρ - R‖₊ ≤ ε, R ≤ ρ}` (41). -/
noncomputable def primal (ρ σ : Matrix d d ℂ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (R : Matrix d d ℂ) (_ : PrimalFeasible ρ ε R), buresSq σ R

/-- `Dual(ρ, σ, ε) = sup_{0 ≤ W ≤ 𝟙} (Tr(Wρ) - ε)₊² / Tr W²σ` (41), with `a/0 = ∞` (`a > 0`) and
`0/0 = 0` (division in `ℝ≥0∞`). -/
noncomputable def dual (ρ σ : Matrix d d ℂ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (W : Matrix d d ℂ) (_ : W.PosSemidef ∧ (1 - W).PosSemidef),
    ENNReal.ofReal (max ((W * ρ).trace.re - ε) 0) ^ 2 / ENNReal.ofReal (W * W * σ).trace.re

/-- The maximisation program of (62):
`sup{2 Tr Bρ - 2εt - Tr Cσ | B, C ≥ 0, B ≤ t𝟙, [[C, B], [B, 𝟙]] ≥ 0}`. The point `B = C = 0`,
`t = 0` is feasible with value `0`, so the supremum of the values truncated at `0` (`ENNReal.ofReal`)
is the supremum of the values. -/
noncomputable def sdpSup (ρ σ : Matrix d d ℂ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (B : Matrix d d ℂ) (C : Matrix d d ℂ) (t : ℝ)
    (_ : B.PosSemidef ∧ C.PosSemidef ∧ ((t : ℂ) • (1 : Matrix d d ℂ) - B).PosSemidef ∧
      (Matrix.fromBlocks C B B 1).PosSemidef),
    ENNReal.ofReal (2 * (B * ρ).trace.re - 2 * ε * t - (C * σ).trace.re)

/-- The minimisation program of (62):
`inf{Tr T | T ≥ 0, Z ∈ ℂ^{d×d}, Re(Z) = R, R ≤ ρ, Tr(ρ - R) ≤ ε, [[σ, Z], [Z†, T]] ≥ 0}`,
`Re(Z) = ½(Z + Z†)`. -/
noncomputable def sdpInf (ρ σ : Matrix d d ℂ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (Z : Matrix d d ℂ) (T : Matrix d d ℂ) (R : Matrix d d ℂ)
    (_ : T.PosSemidef ∧ (1 / 2 : ℂ) • (Z + Zᴴ) = R ∧ (ρ - R).PosSemidef ∧
      (ρ - R).trace.re ≤ ε ∧ (Matrix.fromBlocks σ Z Zᴴ T).PosSemidef),
    ENNReal.ofReal T.trace.re

end MeasSmoothPA


