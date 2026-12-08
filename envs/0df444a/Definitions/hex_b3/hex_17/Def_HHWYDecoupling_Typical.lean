-- Prove2me | Definitions.hex_b3.hex_17.Def_HHWYDecoupling_Typical
-- name    : HHWYDecoupling_Typical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:42.773706+00:00
-- url     : https://prove2.me/theorems/b3179b3c-03d8-5ed3-9962-3b69c4caffae
-- title:
--   The $\delta$-typical projection $\Pi_\delta$ of $\phi^{\otimes n}$ and the random code input $\psi_U^{A'^n}$ on the typical subspace
-- statement:
--   - The **$\delta$-typical projection** $\Pi_\delta$ of $\phi^{\otimes n}$: for $\phi=\sum_xp_x|x\rangle\langle x|$ it projects onto the span of the $|x^n\rangle$ with $\big|-\tfrac1n\log_2p_{x^n}-H(\phi)\big|\le\delta$. Basis-free, it is the spectral projection of $\phi^{\otimes n}$ onto its eigenvalues $\lambda>0$ with $\big|-\tfrac1n\log_2\lambda-H(\phi)\big|\le\delta$. Zero eigenvalues have $-\log p=+\infty$ and are never typical.
--   - **The random code.** The typical subspace $A_\delta\subseteq A^n$, of dimension $t$, is the range of an isometry $J:\mathbb C^t\to A^n$. A unitary $U$ on $A_\delta$ is $JUJ^\dagger$ with $U\in U(t)$. $P$ projects onto $R\subseteq A_\delta$ of dimension $r$, and
--   $$V=\sqrt{t/r}\;P\,(JUJ^\dagger)=\sqrt{|A_\delta|/|R|}\;PU\Pi_\delta.$$
--   - The unnormalized **code input** is $\psi_U^{A'^n}=\mathrm{Tr}_{A^n}\big[(V\otimes1)\,|\phi\rangle\langle\phi|^{\otimes n}\,(V\otimes1)^\dagger\big]$ for a vector $|\phi\rangle^{AA'}$.
--
--   **Formalization Note.** `typicalProj` is Mathlib's continuous functional calculus of an indicator function. The spectrum of a matrix is finite, so the indicator is continuous on it. The paper's basis definition and the spectral one give the same projection, since the condition depends only on the eigenvalue $p_{x^n}$.
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Sec. 3, p. 6 (typical subspace); p. 7 (random code); Sec. 4, p. 9

import Mathlib
import Definitions.hex_f8.hex_97.Def_HHWYDecoupling_Channel

open Matrix
open scoped Kronecker

namespace HHWYDecoupling

/-!
# Typical projections and the random code on the typical subspace (Secs. 3–4)

Hayden, Horodecki, Winter, Yard, *A decoupling approach to the quantum capacity*,
arXiv:quant-ph/0702005v2, Sec. 3, p. 6 (typical subspace), p. 7 (the random code), Sec. 4, p. 9.
-/

/-- The `δ`-(entropy) typical projection `Π_δ` of `ϕ^{⊗n}` (p. 6). For `ϕ = Σ_x p_x |x⟩⟨x|`, the
typical subspace is spanned by the product eigenvectors `|x^n⟩` with
`|−(1/n) log₂ p_{x^n} − H(ϕ)| ≤ δ`. Basis-free: the spectral projection of `ϕ^{⊗n}` onto its
eigenvalues `λ > 0` with `|−(1/n) log₂ λ − H(ϕ)| ≤ δ` (zero eigenvalues have
`−log p = +∞` and are never typical). `H` is the base-2 von Neumann entropy. -/
noncomputable def typicalProj {ι : Type} [Fintype ι] [DecidableEq ι] (ϕ : Matrix ι ι ℂ)
    (n : ℕ) (δ : ℝ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  cfc (fun x : ℝ =>
      if 0 < x ∧ |-(1 / (n : ℝ)) * Real.logb 2 x - QAlgorithms.vnEntropy ϕ| ≤ δ then 1 else 0)
    (tensorPowMat n ϕ)

/-- The random operator `V = √(|A_δ|/|R|) P U` of the proof of Theorem I (p. 7), acting as `0` off
`A_δ` (i.e. `P U Π_δ`). The typical subspace `A_δ ⊆ A^n` of dimension `t` is given by an isometry
`J : ℂ^t → A^n` with range `A_δ`; a unitary `U` on `A_δ` is `J U J†` for `U ∈ U(t)`; `P` is the
projection onto `R ⊆ A_δ`, of dimension `r`. -/
noncomputable def typicalCodeOp {α : Type} [Fintype α] {n t : ℕ}
    (J : Matrix (Fin n → α) (Fin t) ℂ) (P : Matrix (Fin n → α) (Fin n → α) ℂ) (r : ℕ)
    (U : Matrix (Fin t) (Fin t) ℂ) : Matrix (Fin n → α) (Fin n → α) ℂ :=
  ((Real.sqrt ((t : ℝ) / r) : ℝ) : ℂ) • (P * (J * U * Jᴴ))

/-- The unnormalized channel input of the random code (p. 7, Sec. 4, p. 9):
`ψ_U^{A′^n} = Tr_{A^n} [(V ⊗ 1)(ϕ^{AA′})^{⊗n}(V ⊗ 1)†]`, the `A′^n` marginal of the unnormalized
code state `(V ⊗ 1)|ϕ⟩^{⊗n}`. -/
noncomputable def typicalCodeInput {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α']
    {n t : ℕ} (ϕ : α × α' → ℂ) (J : Matrix (Fin n → α) (Fin t) ℂ)
    (P : Matrix (Fin n → α) (Fin n → α) ℂ) (r : ℕ) (U : Matrix (Fin t) (Fin t) ℂ) :
    Matrix (Fin n → α') (Fin n → α') ℂ :=
  WildeQIT.partialTraceLeft
    (ketbra ((typicalCodeOp J P r U ⊗ₖ (1 : Matrix (Fin n → α') (Fin n → α') ℂ)) *ᵥ vecPow n ϕ))

end HHWYDecoupling


