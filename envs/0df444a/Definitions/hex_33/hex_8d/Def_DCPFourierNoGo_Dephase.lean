-- Prove2me | Definitions.hex_33.hex_8d.Def_DCPFourierNoGo_Dephase
-- name    : DCPFourierNoGo_Dephase
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:20.22339+00:00
-- url     : https://prove2.me/theorems/338d6a82-7eca-5834-80ae-272a720981db
-- title:
--   Dephasing channel on a register (Definition 3.4)
-- statement:
--   Let $\rho$ be a state on two registers $R_1\otimes R_2$, with computational basis $\{|x\rangle\}$ of $R_1$. **Dephasing** $R_1$ means measuring $R_1$ in the computational basis without discarding the outcome:
--
--   $$
--   \rho\;\longmapsto\;\sum_x\big(|x\rangle\langle x|_{R_1}\otimes I_{R_2}\big)\,\rho\,\big(|x\rangle\langle x|_{R_1}\otimes I_{R_2}\big).
--   $$
--
--   It zeroes every matrix entry of $\rho$ whose row and column labels differ on $R_1$.
--
--   The same channel is also defined for a register that is read off a larger basis label (for instance one control qubit $b_i$ inside the joint register of Theorem 2.1): with $\Pi_x$ the projector onto the basis states whose register holds $x$, $\rho\mapsto\sum_x\Pi_x\rho\Pi_x$. This is the hybrid step of the proof of Theorem 2.1.
--
--   **Formalization Note** `dephase` is the literal two-register form, with $|x\rangle\langle x|\otimes I$ written as a Kronecker product. `dephaseBy key` takes the register as a function `key` of the basis label, and `dephaseBy Prod.fst` is `dephase`.
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Definition 3.4, p. 7

import Mathlib

/-!
Gupte, Ragavan, Zhandry, arXiv:2609.40062v1, Definition 3.4 (Dephasing channel), p. 7.
-/

open scoped Kronecker

namespace DCPFourierNoGo

/-- **Definition 3.4 (Dephasing channel)**, arXiv:2609.40062v1, p. 7. For a state `ρ` on two
registers `R₁ ⊗ R₂` (basis `α × β`), dephasing `R₁` measures `R₁` without discarding the result:
`ρ ↦ Σ_x (|x⟩⟨x|_{R₁} ⊗ I_{R₂}) ρ (|x⟩⟨x|_{R₁} ⊗ I_{R₂})`. -/
noncomputable def dephase {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  ∑ x : α, (Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * ρ *
    (Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix β β ℂ))

/-- The projector `Π_x = Σ_{e : key e = x} |e⟩⟨e|` onto the basis states whose register `key`
holds the value `x`. -/
noncomputable def keyProj {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (key : ι → κ) (x : κ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun e => if key e = x then 1 else 0

/-- The dephasing channel of Definition 3.4 applied to a register that is read off the
computational-basis label by `key : ι → κ` (for instance one qubit `b_i` inside a composite
register): `ρ ↦ Σ_x Π_x ρ Π_x`. For `ι = α × β` and `key = Prod.fst` this is `dephase`. -/
noncomputable def dephaseBy {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (key : ι → κ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ x : κ, keyProj key x * ρ * keyProj key x

end DCPFourierNoGo


