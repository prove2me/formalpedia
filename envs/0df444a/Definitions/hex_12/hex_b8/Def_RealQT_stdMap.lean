-- Prove2me | Definitions.hex_12.hex_b8.Def_RealQT_stdMap
-- name    : RealQT_stdMap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:54.930871+00:00
-- url     : https://prove2.me/theorems/12b8c3c3-aa43-5f33-b623-02d5fa7d945a
-- title:
--   The standard mapping $\bar\Gamma$ and special symmetric matrices $SY_d(\mathbb R)$
-- statement:
--   The **standard (complex-to-real) mapping** sends a complex matrix $A\in\mathbb C^{d\times d}$ to the real matrix
--
--   $$
--   \bar\Gamma\{A\}=I\otimes_K\operatorname{Re}(A)+J\otimes_K\operatorname{Im}(A)\in\mathbb R^{2d\times 2d},
--   $$
--
--   where $\operatorname{Re}$ and $\operatorname{Im}$ are taken entrywise (Definition A.1). A real matrix $X\in\mathbb R^{2d\times2d}$ is **special symmetric**, $X\in SY_d(\mathbb R)$, if $X^T=X$ and $X$ commutes with $J_d=J\otimes_K\mathbb 1_d$ (Definition A.4).
--
--   $\bar\Gamma$ is the single-system embedding of complex quantum theory into real quantum theory; its image of the Hermitian matrices is $SY_d(\mathbb R)$ (Proposition A.3).
--
--   **Formalization Note** $\mathbb C^d$ is indexed by an arbitrary finite type $\iota$ and $\mathbb R^{2d}$ by $\{0,1\}\times\iota$, the first coordinate being the $\mathbb R^2$ factor.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, S.I. A, Definition A.1 (eq. (18)), p. 23, and Definition A.4, p. 24 (PDF pp. 23–24)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix

namespace RealQT

/-!
# The standard complex-to-real mapping `Γ̄` and special symmetric matrices (Definitions A.1, A.4)

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Supplementary Information A, Definition A.1 (eq. (18)), p. 23, and
Definition A.4 with Proposition A.3 (eq. (21)), p. 24.

`Γ̄ : ℂ^{d×d} → ℝ^{2d×2d}`, `Γ̄{A} = I ⊗ Re A + J ⊗ Im A`. A matrix `X ∈ ℝ^{2d×2d}` is special
symmetric (`X ∈ SY_d(ℝ)`) if it is symmetric and commutes with `J_d = J ⊗ 1_d`.

**Formalization Note.** `ℂ^d` is indexed by an arbitrary finite type `ι` (`d = |ι|`) and
`ℝ^{2d}` by `Fin 2 × ι`, the first factor being the `ℝ²` phase factor of the Kronecker product.
`Re A`, `Im A` are the entrywise real and imaginary parts.
-/

/-- The standard mapping `Γ̄{A} = I ⊗ Re A + J ⊗ Im A` (Definition A.1, eq. (18)). -/
def stdMap {ι : Type*} (A : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  I2 ⊗ₖ A.map Complex.re + J2 ⊗ₖ A.map Complex.im

/-- Special symmetric matrices `SY_d(ℝ)` (Definition A.4): symmetric and commuting with
`J_d = J ⊗ 1_d`. -/
def IsSpecialSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) : Prop :=
  Xᵀ = X ∧ (J2 ⊗ₖ (1 : Matrix ι ι ℝ)) * X = X * (J2 ⊗ₖ (1 : Matrix ι ι ℝ))

end RealQT


