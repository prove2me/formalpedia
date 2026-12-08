-- Prove2me | Definitions.hex_8f.hex_8f.Def_KeylQIT_TwoQubit_Symmetric
-- name    : KeylQIT_TwoQubit_Symmetric
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:30.572578+00:00
-- url     : https://prove2.me/theorems/8f8f9c16-b42e-5375-bf82-0cd8217039d4
-- title:
--   Werner states, isotropic states, the flips $F$, $\widetilde F$ (3.14), and the function $\varepsilon_{U\bar U}$ of (5.43)–(5.44) (corrected case conditions)
-- statement:
--   Let $H=\mathbb C^d$ have arbitrary finite dimension. The **flip** is $F(\psi\otimes\varphi)=\varphi\otimes\psi$; a **Werner state** is a state $\rho$ on $H\otimes H$ with $[U\otimes U,\rho]=0$ for every unitary $U$. With $\widetilde F=\sum_{j,k}|jj\rangle\langle kk|$ (Eq. (3.14)), an **isotropic state** is a state with $[U\otimes\bar U,\rho]=0$ for every unitary $U$ ($\bar U$ the entrywise conjugate), equivalently a fixed point of the twirl $P_{U\bar U}$. For $t=\mathrm{tr}(\sigma\widetilde F)$ put $\gamma=\frac1{d^2}\big(\sqrt t+\sqrt{(d-1)(d-t)}\big)^2$ (Eq. (5.44)) and $\varepsilon_{U\bar U}(\sigma)=H(\gamma)+(1-\gamma)\log_2(d-1)$ if $t\ge1$, and $0$ if $t<1$ (Eq. (5.43), corrected). The convex-hull values are $\sum_j\lambda_j\varepsilon_{U\bar U}(\sigma_j)$ over finite convex decompositions $\rho=\sum_j\lambda_j\sigma_j$ into isotropic states.
--
--   **Formalization Note.** (5.43) prints the case conditions $\mathrm{tr}(\rho\widetilde F)\ge 1/d$ and $\mathrm{tr}(\rho\widetilde F)<0$. Those leave $[0,1/d)$ uncovered. The threshold also contradicts the separability threshold $\mathrm{tr}(\rho\widetilde F)\le 1$ (Eqs. (3.16), (3.20)) and Figure 5.3, which starts at $t=1$. The formula vanishes exactly at $t=1$ ($\gamma=1$), so the conditions are corrected to $t\ge1$ and $t<1$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsections 3.1.2–3.1.3, pp. 24–27; Eqs. (5.43), (5.44), p. 73

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open scoped Matrix Kronecker ComplexOrder

namespace KeylQIT.TwoQubit

/-!
# Werner states, isotropic states and the function `ε_{UŪ}`

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Subsections 3.1.2
and 3.1.3, pp. 24–27 (flip `F`, Werner states, `F̃` of Eq. (3.14), isotropic states, twirls
(3.10), (3.18)); Eqs. (5.43), (5.44), p. 73.

`H = ℂ^d` (arbitrary finite dimension) is indexed by a finite type `ι` with `d = Fintype.card ι`;
`H ⊗ H` by `ι × ι`, `|jk⟩ = |j⟩ ⊗ |k⟩` being the basis vector at `(j, k)`. Unitaries on `H` are
`Matrix.unitaryGroup ι ℂ`, `Ū` the entrywise complex conjugate in the canonical basis.
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **flip** `F(ψ ⊗ φ) = φ ⊗ ψ`, p. 24: `F_{(i,j),(k,l)} = 1` iff `(i, j) = (l, k)`. -/
def flipOp : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- **Werner state**, p. 24: a state `ρ` on `H ⊗ H` with `[U ⊗ U, ρ] = 0` for every unitary `U`
on `H`. (These are exactly the fixed points of the twirl `P_{UU}` of (3.10).) -/
def IsWernerState (ρ : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
  QAlgorithms.IsDensityMatrix ρ ∧
    ∀ U ∈ Matrix.unitaryGroup ι ℂ, (U ⊗ₖ U) * ρ = ρ * (U ⊗ₖ U)

/-- `F̃ = (Id ⊗ Θ)F = |Ψ⟩⟨Ψ| = Σ_{j,k} |jj⟩⟨kk|`, Eq. (3.14), p. 26:
`F̃_{(i,j),(k,l)} = 1` iff `i = j` and `k = l`. -/
def isoFlipOp : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- **Isotropic state**, p. 26: a state `τ` on `H ⊗ H` with `[U ⊗ Ū, τ] = 0` for every unitary
`U` on `H` (`Ū` the componentwise complex conjugate in the canonical basis). By p. 27 these are
exactly the fixed points `P_{UŪ}τ = τ` of the twirl (3.18). -/
def IsIsotropicState (ρ : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
  QAlgorithms.IsDensityMatrix ρ ∧
    ∀ U ∈ Matrix.unitaryGroup ι ℂ, (U ⊗ₖ U.map star) * ρ = ρ * (U ⊗ₖ U.map star)

/-- `γ` of Eq. (5.44), p. 73, as a function of `d` and `t = tr(ρF̃)`:
`γ = (1/d²) (√t + √((d − 1)(d − t)))²`. -/
noncomputable def isoGamma (d : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt t + Real.sqrt (((d : ℝ) - 1) * ((d : ℝ) - t))) ^ 2 / (d : ℝ) ^ 2

/-- The function `ε_{UŪ}` of Eq. (5.43), p. 73, as a function of `d` and `t = tr(ρF̃)`, with the
case conditions **corrected** to `t ≥ 1` / `t < 1` (printed: `t ≥ 1/d` / `t < 0`, which leave the
gap `[0, 1/d)` uncovered and put the threshold below the separability threshold `t = 1`; Figure 5.3
starts at `t = 1`, where `γ = 1` and the formula vanishes):
`ε = H(γ) + (1 − γ) log₂(d − 1)` for `t ≥ 1`, and `ε = 0` for `t < 1`; `H` is the binary entropy
in bits (5.16). -/
noncomputable def isoEpsilon (d : ℕ) (t : ℝ) : ℝ :=
  if 1 ≤ t then
    QAlgorithms.binEntropy2 (isoGamma d t) + (1 - isoGamma d t) * Real.logb 2 ((d : ℝ) - 1)
  else 0

/-- `ε_{UŪ}(σ)` of Eq. (5.43) for a state `σ` on `H ⊗ H`, `d = dim H`, `t = tr(σF̃)`. -/
noncomputable def epsilonUUbar (σ : Matrix (ι × ι) (ι × ι) ℂ) : ℝ :=
  isoEpsilon (Fintype.card ι) (σ * isoFlipOp).trace.re

/-- The set of values `Σ_j λ_j ε_{UŪ}(σ_j)` over all finite convex decompositions
`ρ = Σ_j λ_j σ_j` (`λ_j ≥ 0`, `Σ_j λ_j = 1`) of `ρ` into isotropic states `σ_j`
(`P_{UŪ}σ_j = σ_j`), as in Eqs. (5.35) and (5.45). -/
def isoHullValues (ρ : Matrix (ι × ι) (ι × ι) ℂ) : Set ℝ :=
  {e | ∃ (n : ℕ) (w : Fin n → ℝ) (σ : Fin n → Matrix (ι × ι) (ι × ι) ℂ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, IsIsotropicState (σ j)) ∧
      ρ = ∑ j, (w j : ℂ) • σ j ∧ e = ∑ j, w j * epsilonUUbar (σ j)}

/-- Sanity check: at `t = 1` the corrected `ε` formula has `γ = 1`. -/
example (d : ℕ) (hd : 1 ≤ d) : isoGamma d 1 = 1 := by
  unfold isoGamma
  have h : ((d : ℝ) - 1) * ((d : ℝ) - 1) = ((d : ℝ) - 1) ^ 2 := by ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [h, Real.sqrt_sq (by linarith), Real.sqrt_one]
  have : (d : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end KeylQIT.TwoQubit


