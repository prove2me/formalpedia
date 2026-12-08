-- Prove2me | Definitions.hex_d6.hex_18.Def_BeyondKappaQLS_Augmented
-- name    : BeyondKappaQLS_Augmented
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:45.391763+00:00
-- url     : https://prove2.me/theorems/d618678f-3627-5a80-8702-1ee333af6068
-- title:
--   The augmented-matrix block encoding $G_0$, $G_1$, $\Pi_0$, $\Pi_1$ of Corollary 9 (Eq. (100))
-- statement:
--   For $\beta>0$, oracles $O_A$ on $\mathbb C^{n_A}\otimes\mathbb C^N$ and $O_b$ on $\mathbb C^N$:
--   $$G_1^\dagger=\frac1{\sqrt{\beta^2+1}}\big[\beta(\langle0|\otimes I)O_A\ \ -\langle0|\otimes O_b\big],\qquad G_0=\begin{bmatrix}|0\rangle\otimes I&0\\0&|0\rangle\otimes|0\rangle\end{bmatrix}$$
--   (Eq. (100)), mapping between $\mathbb C^N\oplus\mathbb C$ and $(\mathbb C^{n_A}\otimes\mathbb C^N)\oplus(\mathbb C^{n_A}\otimes\mathbb C^N)$. Further, $G_1=(G_1^\dagger)^\dagger$, $\Pi_0=G_0G_0^\dagger$, $\Pi_1=G_1G_1^\dagger$, the augmented matrix $\frac1{\sqrt{\beta^2+1}}[\beta A\ \ -|b\rangle]$, and the vectors $[y;a]\in\mathbb C^N\oplus\mathbb C$.
--
--   **Formalization Note** Direct sums are indexed by sum types: `Fin N ⊕ Unit` for $\mathbb C^N\oplus\mathbb C$ and `(Fin nA × Fin N) ⊕ (Fin nA × Fin N)` for the codomain. The isometry property and the block-encoding identity are part of Corollary 9.
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Eqs. (91)-(93) (p. 29), Corollary 9 Eq. (100) (p. 31)

import Mathlib

set_option autoImplicit false

/-!
The augmented-matrix block encoding of Corollary 9 (A. M. Dalzell, J. Li, Y. Su, *Faster quantum
linear system solver beyond the condition number*, arXiv:2607.07691v2, Eqs. (91)-(93), p. 29,
and Eq. (100), p. 31).

Registers: the system `Fin N`, the block-encoding ancilla `Fin nA` of `O_A`. The domain of `G₀` is
`ℂ^N ⊕ ℂ` (index `Fin N ⊕ Unit`; `[y; a]` is `Sum.elim y (fun _ => a)`), and `G₀`, `G₁` map into
`(ℂ^{nA} ⊗ ℂ^N) ⊕ (ℂ^{nA} ⊗ ℂ^N)` (index `(Fin nA × Fin N) ⊕ (Fin nA × Fin N)`), the two blocks of
`G₁† = (1/√(β²+1)) [β (⟨0| ⊗ I) O_A, −⟨0| ⊗ O_b]`.
-/

noncomputable section

open Matrix

namespace BeyondKappaQLS

variable {N nA : ℕ} [NeZero N] [NeZero nA]

/-- The column vector `[y; a]` in `ℂ^N ⊕ ℂ`. -/
def augVec (y : Fin N → ℂ) (a : ℂ) : Fin N ⊕ Unit → ℂ :=
  Sum.elim y (fun _ => a)

/-- The isometry `G₀ = [[|0⟩ ⊗ I, 0], [0, |0⟩ ⊗ |0⟩]]` (arXiv:2607.07691v2, Eq. (100), p. 31);
it makes no query. -/
def augG0 (N nA : ℕ) [NeZero N] [NeZero nA] :
    Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Matrix.of fun p j => if p.1 = 0 ∧ p.2 = j then 1 else 0) 0 0
    (Matrix.of fun p _ => if p = (0, 0) then 1 else 0)

/-- `G₁† = (1/√(β²+1)) [β (⟨0| ⊗ I) O_A, −⟨0| ⊗ O_b]` (arXiv:2607.07691v2, Eq. (100), p. 31). -/
def augG1adj (β : ℝ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) ℂ :=
  ((Real.sqrt (β ^ 2 + 1) : ℂ))⁻¹ •
    Matrix.fromCols ((β : ℂ) • Matrix.of fun i q => OA (0, i) q)
      (-(Matrix.of fun i (q : Fin nA × Fin N) => if q.1 = 0 then Ob i q.2 else 0))

/-- The isometry `G₁ = (G₁†)†` (arXiv:2607.07691v2, Eq. (100), p. 31). -/
def augG1 (β : ℝ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) : Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N) ℂ :=
  (augG1adj β OA Ob)ᴴ

/-- The rescaled augmented matrix `(1/√(β²+1)) [βA, −|b⟩]` (arXiv:2607.07691v2, Corollary 9,
p. 31). -/
def augMatrix (β : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ) :
    Matrix (Fin N) (Fin N ⊕ Unit) ℂ :=
  ((Real.sqrt (β ^ 2 + 1) : ℂ))⁻¹ • Matrix.fromCols ((β : ℂ) • A) (Matrix.of fun i _ => -b i)

/-- `Π₀ = G₀ G₀†`. -/
def augPi0 (N nA : ℕ) [NeZero N] [NeZero nA] :
    Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) ℂ :=
  augG0 N nA * (augG0 N nA)ᴴ

/-- `Π₁ = G₁ G₁†`. -/
def augPi1 (β : ℝ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) :
    Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) ℂ :=
  augG1 β OA Ob * augG1adj β OA Ob

end BeyondKappaQLS


