-- Prove2me | Definitions.hex_be.hex_d3.Def_QEntropyRemainder_SlaterExample
-- name    : QEntropyRemainder_SlaterExample
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:49.797814+00:00
-- url     : https://prove2.me/theorems/bed31b0d-23ee-5090-861b-02f8b33e1b9d
-- title:
--   The Example's states: $\rho=P_\wedge/\operatorname{Tr}P_\wedge$ on $\mathbb C^N\otimes\mathbb C^N$ and $\sigma=\rho_1\otimes\rho_2$
-- statement:
--   On $\mathcal H\otimes\mathcal H$ with $\mathcal H=\mathbb C^N$: the swap $\mathrm{SWAP}|a\rangle\otimes|b\rangle=|b\rangle\otimes|a\rangle$; the projection onto the antisymmetric subspace $\mathcal H\wedge\mathcal H$, $P_\wedge=\tfrac12(I-\mathrm{SWAP})$; the **Example's $\rho$**, the normalized projection $\rho=P_\wedge/\operatorname{Tr}P_\wedge$; and the **Example's $\sigma$**, the tensor product of the one-particle reduced density matrices, $\sigma=\operatorname{Tr}_2\rho\otimes\operatorname{Tr}_1\rho$ (p. 3).
--
--   **Formalization Note** The paper takes $\rho$ to be the two-particle reduced density matrix of the $N$-particle Slater determinant and says it *is* the normalized projection onto $\mathcal H\wedge\mathcal H$; the Lean defines $\rho$ as that normalized projection. That $\sigma$ is the normalized identity is proved in the Example milestone, not built into the definition.
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Example (Section 2.1), p. 3

import Mathlib
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QEntropyRemainder

/-!
# The Example of Section 2.1: antisymmetric projection, `ρ` and `σ`

Carlen and Lieb, arXiv:1402.3840v2, Example, p. 3. `H = ℂ^N` with basis indexed by `Fin N`;
`H ⊗ H` is indexed by `Fin N × Fin N`. The two-particle reduced density matrix of the
`N`-particle Slater determinant is, as the paper says, the normalized projection onto `H ∧ H`;
here `ρ` is defined as that normalized projection, and `σ` as the tensor product of the
one-particle reduced density matrices `Tr₂ ρ ⊗ Tr₁ ρ`.
-/

/-- The swap operator on `ℂ^N ⊗ ℂ^N`, `SWAP |a⟩ ⊗ |b⟩ = |b⟩ ⊗ |a⟩`. -/
def swapOp (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The orthogonal projection onto the antisymmetric subspace `H ∧ H ⊂ H ⊗ H`,
`P∧ = (I − SWAP)/2`. -/
def antisymProj (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 / 2 : ℂ) • (1 - swapOp N)

/-- The Example's `ρ`: the normalized projection onto `H ∧ H`, `ρ = P∧ / Tr P∧`
(for `N ≥ 2`, `Tr P∧ = N(N−1)/2`). -/
def slaterRho (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((antisymProj N).trace)⁻¹ • antisymProj N

/-- The Example's `σ`: the tensor product of the one-particle reduced density matrices of `ρ`,
`σ = Tr₂ ρ ⊗ Tr₁ ρ`. -/
def slaterSigma (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ptrace2 (slaterRho N) ⊗ₖ ptrace1 (slaterRho N)

/-! ### Sanity checks -/

/-- `SWAP` maps `|0⟩ ⊗ |1⟩` to `|1⟩ ⊗ |0⟩`. -/
example : swapOp 2 (1, 0) (0, 1) = 1 := by simp [swapOp]

end QEntropyRemainder


