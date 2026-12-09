-- Prove2me | Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation
-- name    : AdvFTQC_Codes_PolyEvaluation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T07:25:34.975512+00:00
-- url     : https://prove2.me/theorems/f94b54bb-f0b3-543d-9682-fecb239e30c3
-- title:
--   Polynomial spaces $\mathbb F_q[X_1,\dots,X_u]^M_A$ and evaluation maps $\mathrm{ev}_E$ (Definition 3.5)
-- statement:
--   Definition 3.5 of arXiv:2608.16857v2 (p. 20).
--
--   Let $F$ be a field (the paper's $\mathbb F_q$) and let the variables be indexed by a finite set $\iota$ (the paper's $X_1,\dots,X_u$).
--
--   - For $M\subseteq\mathbb R^\iota$, $F[X]^M$ is the span of the monomials $X^e=\prod_i X_i^{e_i}$ with exponent vector $e\in M\cap\mathbb Z_{\ge0}^\iota$.
--   - For $A\subseteq F^\iota$, $F[X]^M_A\subseteq F[X]^M$ is the subspace of polynomials that vanish at every point of $A$.
--   - For a family of points $p\mapsto x_p\in F^\iota$ indexed by a set $P$, $\mathrm{ev}(f)=(f(x_p))_{p\in P}\in F^P$. For $E\subseteq F^\iota$ this is the paper's $\mathrm{ev}_E(f)=(f(x))_{x\in E}$ ($P=E$). For a product $E=E_1\times\dots\times E_u$ the points are indexed by $\prod_i E_i$.
--   - The one-variable case uses the polynomial ring $F[X]$. For $M\subseteq\mathbb R$, $F[X]^M$ is the span of the monomials $X^e$ with $e\in M\cap\mathbb Z_{\ge0}$, and $F[X]^M_A$ consists of its members with a root at every point of $A\subseteq F$. For a finite set $E\subseteq F$, $\mathrm{ev}_E(f)=(f(x))_{x\in E}$.
--
--   For $E\subseteq F$ and $k\in\mathbb N$, the code $\mathrm{ev}_E(F[X]^{[0,k)})$ is the Reed–Solomon code.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.5, p. 20

import Mathlib

namespace AdvFTQC.Codes

/-!
Definition 3.5 (arXiv:2608.16857v2, p. 20): polynomial spaces with prescribed monomial
exponents, vanishing conditions, and evaluation maps.

Variables are indexed by a finite type `ι` (the paper's `X₁, …, X_u`, `ι = [u]`); exponent sets
`M ⊆ ℝ^ι` are subsets of real vectors, as in the paper, and a monomial `X^e` (`e ∈ ℤ^ι_{≥0}`) is
allowed iff `e ∈ M`. The univariate case (`F[X]` with `M ⊆ ℝ`) uses Mathlib's `Polynomial`.
-/

variable (F : Type*) [Field F]

/-- Definition 3.5: `F[X₁, …, X_u]^M`, the span of the monomials `X^e` with `e ∈ M ∩ ℤ^u_{≥0}`. -/
noncomputable def polySpace {ι : Type*} (M : Set (ι → ℝ)) : Submodule F (MvPolynomial ι F) :=
  MvPolynomial.restrictSupport F {e : ι →₀ ℕ | (fun i => ((e i : ℕ) : ℝ)) ∈ M}

/-- Definition 3.5: `F[X₁, …, X_u]^M_A`, the polynomials in `F[X₁, …, X_u]^M` that vanish at
every point of `A ⊆ F^u`. -/
noncomputable def polySpaceVanishing {ι : Type*} (M : Set (ι → ℝ)) (A : Set (ι → F)) :
    Submodule F (MvPolynomial ι F) :=
  polySpace F M ⊓ ⨅ a ∈ A, LinearMap.ker (MvPolynomial.aeval (R := F) a).toLinearMap

/-- Definition 3.5: the evaluation map `ev_E(f) = (f(x))_{x ∈ E}` at a family of points
`pt : P → F^ι` (for `E ⊆ F^u` take `P = E` and `pt` the inclusion; for a product
`E = E₁ × ⋯ × E_u` take `P = ∏ᵢ Eᵢ`). -/
noncomputable def evalAt {ι P : Type*} (pt : P → ι → F) : MvPolynomial ι F →ₗ[F] (P → F) where
  toFun f := fun p => MvPolynomial.eval (pt p) f
  map_add' := by intro f g; funext p; simp
  map_smul' := by intro r f; funext p; simp

/-- Definition 3.5 for one variable: `F[X]^M`, the span of the monomials `X^e` with
`e ∈ M ∩ ℤ_{≥0}`, for `M ⊆ ℝ`. -/
noncomputable def polySpace1 (M : Set ℝ) : Submodule F (Polynomial F) :=
  Submodule.span F ((fun e : ℕ => (Polynomial.X : Polynomial F) ^ e) '' {e : ℕ | (e : ℝ) ∈ M})

/-- Definition 3.5 for one variable: `F[X]^M_A`, the polynomials of `F[X]^M` with a root at every
point of `A ⊆ F`. -/
noncomputable def polySpace1Vanishing (M : Set ℝ) (A : Set F) : Submodule F (Polynomial F) :=
  polySpace1 F M ⊓ ⨅ a ∈ A, LinearMap.ker (Polynomial.leval a)

/-- Definition 3.5 for one variable: `ev_E(f) = (f(x))_{x ∈ E} ∈ F^E` for `E ⊆ F` (a finite set,
as `F` is finite). -/
noncomputable def evalOn1 (E : Finset F) : Polynomial F →ₗ[F] (E → F) where
  toFun f := fun x => f.eval (x : F)
  map_add' := by intro f g; funext x; simp
  map_smul' := by intro r f; funext x; simp

end AdvFTQC.Codes


