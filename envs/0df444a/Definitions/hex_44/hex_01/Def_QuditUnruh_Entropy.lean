-- Prove2me | Definitions.hex_44.hex_01.Def_QuditUnruh_Entropy
-- name    : QuditUnruh_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:51.669874+00:00
-- url     : https://prove2.me/theorems/44014438-4dd2-5816-b070-5ec74b463d34
-- title:
--   Density matrices, von Neumann entropy and countable separability on $\ell^2(\iota)$
-- statement:
--   Operators on a Hilbert space with a countable orthonormal basis indexed by $\iota$ are matrices $\rho=(\langle i|\rho|j\rangle)_{i,j\in\iota}$; the output of the qudit Unruh channel lives on a $d$-mode Fock space with basis $\mathbb N^d$ (p. 3: "the output state is infinite dimensional").
--
--   1. A **spectral decomposition** of $\rho$ is an orthonormal basis $(u_a)_{a\in\iota}$ of $\ell^2(\iota)$ and weights $\lambda_a\ge0$ with $\rho_{jj'}=\sum_a\lambda_a u_a(j)\overline{u_a(j')}$ for all $j,j'$ (convergent series).
--   2. $\rho$ is a **density matrix** if it has a spectral decomposition with $\sum_a\lambda_a=1$ (positive trace-class of trace one; for finite $\iota$, positive semidefinite with trace one).
--   3. The **von Neumann entropy** $H(\rho)=-\sum_a\lambda_a\log\lambda_a\in[0,\infty]$ (natural logarithm, $0\log0=0$), the infimum over spectral decompositions; all decompositions give the same value, and a matrix with none gets $\infty$.
--   4. The **Shannon entropy** $H(p)=-\sum_ip_i\log p_i$ of a finite weight vector.
--   5. A matrix on $R\otimes E$ ($E$ possibly infinite-dimensional) is **separable** if it is a countable convex combination $\sum_xq_x\,\sigma_x\otimes\tau_x$ of products of density matrices, converging entrywise (Definition 3, Eq. (25)).
--
--   **Formalization Note.** Lean's Mathlib has no trace or functional calculus for trace-class operators on $\ell^2$, so the entropy is defined from a spectral decomposition. The eigenvalue family of a positive trace-class operator is unique up to reindexing, and zero eigenvalues contribute $0$, so the infimum is attained by every decomposition. An $\mathbb N$-indexed family covers every finite or countable alphabet in (25).
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Section 2.1 (p. 3), Section 2.3 (pp. 4-6), Definition 3 and Eq. (25) (p. 6)

import Mathlib

/-!
# Density matrices, von Neumann entropy and separability on countable index types

Jochym-O'Connor, Brádler, Wilde, *Trade-off coding for universal qudit cloners motivated by
the Unruh effect*, arXiv:1103.0286v2, Section 2.1 (p. 3: "the output state is infinite
dimensional"), Section 2.3 (entropies, pp. 4-6) and Definition 3 (p. 6, separable states in (25)).

The output of the qudit Unruh channel lives on the d-mode Fock space, whose standard basis is
indexed by the countable type of occupation vectors `Fin d → ℕ`. Operators are therefore written
as matrices `Matrix ι ι ℂ` over an arbitrary (in practice countable) index type `ι`, with
entries `⟨i|ρ|j⟩`; Hilbert-space vectors are elements of `ℓ²(ι) = lp (fun _ : ι => ℂ) 2`.
-/

open scoped ENNReal

namespace QuditUnruh

/-- **Spectral decomposition** of a matrix `ρ` indexed by `ι`: an orthonormal basis
`(u_a)_{a ∈ ι}` of `ℓ²(ι)` and nonnegative weights `λ_a` with
`ρ_{jj'} = ∑_a λ_a u_a(j) conj(u_a(j'))` for every entry, the series converging (`HasSum`),
i.e. `ρ = ∑_a λ_a |u_a⟩⟨u_a|` entrywise. A positive trace-class operator on `ℓ²(ι)` has one
(its eigenbasis), and the family `λ` is then its eigenvalue family, unique up to
reindexing. A matrix with no such decomposition (not positive, or not trace class) is never a
state. -/
structure SpectralDecomp {ι : Type} (ρ : Matrix ι ι ℂ) where
  /-- The orthonormal eigenbasis of `ℓ²(ι)`. -/
  basis : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2)
  /-- The eigenvalues. -/
  eig : ι → ℝ
  eig_nonneg : ∀ a, 0 ≤ eig a
  hasSum : ∀ j j' : ι,
    HasSum (fun a => (eig a : ℂ) * (basis a : ι → ℂ) j * star ((basis a : ι → ℂ) j')) (ρ j j')

/-- **Density matrix** on `ℓ²(ι)`: a matrix with a spectral decomposition whose (nonnegative)
eigenvalues sum to `1`, i.e. a positive trace-class operator of trace one. For finite `ι`
this is the usual "positive semidefinite with trace one". -/
def IsDensityMatrix {ι : Type} (ρ : Matrix ι ι ℂ) : Prop :=
  ∃ s : SpectralDecomp ρ, HasSum s.eig 1

/-- **Von Neumann entropy** `H(ρ) = -∑_a λ_a log λ_a` (natural logarithm, `0 log 0 = 0` via
`Real.negMulLog`), valued in `[0, ∞]`. It is the infimum over all spectral decompositions of
`ρ` of the entropy sum of the eigenvalues; since the eigenvalue family of a positive
trace-class operator is unique up to reindexing (zero eigenvalues contribute `0`), every
decomposition gives the same value and the infimum is that value. A matrix without a spectral
decomposition gets `⊤` (never a channel output of a state). For finite `ι` this is the usual
von Neumann entropy. -/
noncomputable def vnEntropy {ι : Type} (ρ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨅ s : SpectralDecomp ρ, ∑' a, ENNReal.ofReal (Real.negMulLog (s.eig a))

/-- **Shannon entropy** `H(p) = -∑_i p_i log p_i` of a finitely supported weight vector
(natural logarithm, `0 log 0 = 0`). -/
noncomputable def shannon {α : Type} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

/-- **Separable state** on `R ⊗ E` with `R` finite-dimensional and `E` possibly infinite
dimensional (countable basis): a countable convex combination
`ρ = ∑_x q_x σ_x ⊗ τ_x` of product density matrices, the series converging entrywise
(Definition 3, Eq. (25), with a countable alphabet `X`; indexing by `ℕ` covers every finite
or countable alphabet, unused indices having weight `0`). -/
def IsSeparable {R E : Type} (ρ : Matrix (R × E) (R × E) ℂ) : Prop :=
  ∃ (q : ℕ → ℝ) (σ : ℕ → Matrix R R ℂ) (τ : ℕ → Matrix E E ℂ),
    (∀ x, 0 ≤ q x) ∧ HasSum q 1 ∧ (∀ x, IsDensityMatrix (σ x)) ∧
      (∀ x, IsDensityMatrix (τ x)) ∧
      ∀ i j : R × E, HasSum (fun x => (q x : ℂ) * σ x i.1 j.1 * τ x i.2 j.2) (ρ i j)

end QuditUnruh


