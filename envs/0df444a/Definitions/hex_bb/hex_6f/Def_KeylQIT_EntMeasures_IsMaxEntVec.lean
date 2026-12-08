-- Prove2me | Definitions.hex_bb.hex_6f.Def_KeylQIT_EntMeasures_IsMaxEntVec
-- name    : KeylQIT_EntMeasures_IsMaxEntVec
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:06.221171+00:00
-- url     : https://prove2.me/theorems/bb6fd630-4bcf-513d-a37f-c6036d232b04
-- title:
--   Maximally entangled vectors $\Psi=d^{-1/2}\sum_j\varphi_j\otimes\psi_j$ ((3.2))
-- statement:
--   A vector $\Psi\in\mathcal H\otimes\mathcal H$, $d=\dim\mathcal H$, is **maximally entangled** if $\Psi=d^{-1/2}\sum_{j=1}^d\varphi_j\otimes\psi_j$ (3.2) for two orthonormal bases $\varphi_1,\dots,\varphi_d$ and $\psi_1,\dots,\psi_d$ of $\mathcal H$.
--
--   **Formalization Note** $\mathcal H=\mathbb C^a$; the bases are the columns of two unitary matrices $U,V$, so $\Psi(x,y)=d^{-1/2}\sum_jU_{xj}V_{yj}$. The definition also asks $\Psi$ to be a unit vector; this follows from the formula when $d\ge1$ and only excludes $d=0$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (3.2), p. 24

import Mathlib
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec

namespace KeylQIT.EntMeasures

/-- **Maximally entangled vector** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Equation (3.2), p. 24, and Subsection 3.1.1): a vector of `H ⊗ H`,
`dim H = d`, of the form `Ψ = d^{-1/2} ∑_{j=1}^d φ_j ⊗ ψ_j` with two orthonormal bases
`φ_1, …, φ_d` and `ψ_1, …, ψ_d` of `H`. The state `|Ψ⟩⟨Ψ|` is then *maximally entangled*.

**Formalization Note** `H = ℂ^a` for a finite type `a`, `d = card a`. The orthonormal bases are
the columns of two unitary matrices `U`, `V` (`φ_j = U(·, j)`, `ψ_j = V(·, j)`), so
`Ψ(x, y) = d^{-1/2} ∑_j U x j · V y j`. The clause `IsUnitVec Ψ` (published
`DHRUniq.IsUnitVec`) follows from the formula whenever `a` is nonempty; it only excludes the
zero-dimensional space `a = ∅`, where there is no state at all. -/
def IsMaxEntVec {a : Type} [Fintype a] [DecidableEq a] (Ω : a × a → ℂ) : Prop :=
  DHRUniq.IsUnitVec Ω ∧
    ∃ U V : Matrix a a ℂ, U ∈ Matrix.unitaryGroup a ℂ ∧ V ∈ Matrix.unitaryGroup a ℂ ∧
      ∀ x y, Ω (x, y) = ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * ∑ j, U x j * V y j

end KeylQIT.EntMeasures


