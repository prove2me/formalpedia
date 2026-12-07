-- Prove2me | Definitions.hex_94.hex_74.Def_ApproxQCA1D_Index
-- name    : ApproxQCA1D_Index
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:55.122609+00:00
-- url     : https://prove2.me/theorems/9474b0cd-b7a3-5dee-8af3-3aa980960fc7
-- title:
--   The GNVW index via boundary algebras
-- statement:
--   Let $\alpha$ be an exactly locality-preserving and exactly locally surjective homomorphism of range $1$, either $\alpha:A_{[a,b]}\to A_\Omega$ on an interval $\Omega\supseteq[a,b]$ with $b-a\ge 8$, or an exact QCA of range $1$ on a circle $\mathbb Z/N\mathbb Z$. For a pair of adjacent sites $[n,n+1]$ whose window $[n-2,n+3]$ lies in the domain, the image factors as $\alpha(A_{[n,n+1]})=\tilde L\otimes\tilde R$ with the **boundary algebras** (Eq. (5.1))
--   $$\tilde R=\alpha(A_{[n,n+1]})\cap A_{[n+1,n+2]},\qquad \tilde L=\alpha(A_{[n,n+1]})\cap A_{[n-1,n]}.$$
--   The **GNVW index** (Gross–Nesme–Vogts–Werner) is the rate of right-moving quantum information,
--   $$\operatorname{ind}(\alpha)=\sqrt{\frac{\dim_{\mathbb C}\tilde R}{\dim_{\mathbb C}A_{n+1}}}=\frac{d_{\tilde R}}{d_{n+1}},$$
--   where $\tilde R\cong M_{d_{\tilde R}}(\mathbb C)$. It equals $1$ for the identity and $d$ for the right shift $\alpha(A_x)=A_{x+1}$ on qudits of dimension $d$ (and $1/d$ for the left shift).
--
--   The pair is fixed as $[a+2,a+3]$ on an interval domain $[a,b]$ (`gnvwI`) and as $[1,2]$ on a circle (`gnvwC`); the index does not depend on this choice.
--
--   This is the invariant to which the approximate index of Theorems 3.3 and 3.4 reduces in the exact case.
--
--   **Formalization Note** The paper recalls the GNVW index without defining it (p. 5, citing Gross–Nesme–Vogts–Werner, CMP 310 (2012), and Remark 4.11 of Ranard–Walter–Witteveen, AHP 23 (2022)); this definition uses the boundary algebras of Eq. (5.1) and Remark 5.2. The intersection is taken as subspaces, $\dim$ is the complex dimension.
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 5 (GNVW index, Section 3), p. 7 (Eq. (5.1)), pp. 7–8 (Remark 5.2); Gross–Nesme–Vogts–Werner, Commun. Math. Phys. 310 (2012) 419–454

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg
import Definitions.hex_e7.hex_1b.Def_ApproxQCA1D_SpinChain

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ApproxQCA1D

/-! # The GNVW index via boundary algebras (arXiv:2603.08702v1, Section 3 p. 5 and Eq. (5.1),
p. 7; Gross–Nesme–Vogts–Werner, CMP 310 (2012))

For an exactly locality-preserving and exactly locally surjective homomorphism of range 1, the
image of a pair of adjacent sites `[n, n+1]` factors as `α(A_{[n,n+1]}) = L̃ ⊗ R̃` with the
boundary algebras (Eq. (5.1))
`R̃ = α(A_{[n,n+1]}) ∩ A_{[n+1,n+2]}`, `L̃ = α(A_{[n,n+1]}) ∩ A_{[n-1,n]}`.
The GNVW index is the rate of right-moving quantum information,
`ind(α) = sqrt(dim R̃ / dim A_{n+1})`
(dimensions as complex vector spaces; `dim A_{n+1} = d_{n+1}²`). It equals `1` for the identity
and `d` for the right shift `α(A_x) = A_{x+1}` on qudits of dimension `d`. The pair `[n, n+1]` is
fixed below (`n = a + 2` on an interval domain `[a, b]`, `n = 1` on a circle) so that the whole
window `[n-2, n+3]` of Remark 5.2 lies in the domain; the index does not depend on this choice. -/

variable {p q : ℤ} {d : IntervalSites p q → ℕ}

/-- The right boundary algebra `R̃ = α(A_{[a+2,a+3]}) ∩ A_{[a+3,a+4]}` of a homomorphism
`α : A_{[a,b]} → A_Ω` on an interval `Ω = [p, q]` (as a subspace of `A_Ω`). -/
def rightBoundaryI (a b : ℤ) (α : regionAlg d (ivI a b) →⋆ₐ[ℂ] Obs d) : Submodule ℂ (Obs d) :=
  Submodule.span ℂ (imgOf α (regionAlg d (ivI (a + 2) (a + 3)))) ⊓
    Subalgebra.toSubmodule (regionAlg d (ivI (a + 3) (a + 4))).toSubalgebra

/-- The GNVW index of an exactly locality-preserving, exactly locally surjective homomorphism
`α : A_{[a,b]} → A_Ω` of range 1 on an interval: `sqrt(dim R̃ / dim A_{a+3})`. -/
def gnvwI (a b : ℤ) (α : regionAlg d (ivI a b) →⋆ₐ[ℂ] Obs d) : ℝ :=
  Real.sqrt ((Module.finrank ℂ (rightBoundaryI a b α) : ℝ) /
    (Module.finrank ℂ (Subalgebra.toSubmodule (regionAlg d (ivI (a + 3) (a + 3))).toSubalgebra) : ℝ))

variable {N : ℕ} [NeZero N] {e : ZMod N → ℕ}

/-- The right boundary algebra `R̃ = α(A_{[1,2]}) ∩ A_{[2,3]}` of an automorphism of the
circle `ℤ/Nℤ`. -/
def rightBoundaryC (α : Obs e →⋆ₐ[ℂ] Obs e) : Submodule ℂ (Obs e) :=
  Submodule.span ℂ (α '' (regionAlg e (ivC 1 2) : Set (Obs e))) ⊓
    Subalgebra.toSubmodule (regionAlg e (ivC 2 3)).toSubalgebra

/-- The GNVW index of an exact QCA of range 1 on the circle `ℤ/Nℤ`: `sqrt(dim R̃ / dim A_2)`. -/
def gnvwC (α : Obs e →⋆ₐ[ℂ] Obs e) : ℝ :=
  Real.sqrt ((Module.finrank ℂ (rightBoundaryC α) : ℝ) /
    (Module.finrank ℂ (Subalgebra.toSubmodule (regionAlg e (ivC 2 2)).toSubalgebra) : ℝ))

end ApproxQCA1D


