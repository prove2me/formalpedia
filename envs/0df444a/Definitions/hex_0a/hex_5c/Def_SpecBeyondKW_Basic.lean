-- Prove2me | Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic
-- name    : SpecBeyondKW_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:47.291326+00:00
-- url     : https://prove2.me/theorems/0a5cc343-1ad6-567a-9754-542c01ef197f
-- title:
--   Sorted spectrum, d_TV, Schatten norms, purifications, top-k restrictions and the n-copy measurement law
-- statement:
--   Basic objects of Section 3.1 (p. 15) and the measurement model of Theorem 1.1 (pp. 3–4).
--
--   - $\mathrm{spec}(A)=(\lambda_1(A)\ge\dots\ge\lambda_d(A))$ for Hermitian $A\in\mathbb C^{d\times d}$ (Mathlib's sorted `eigenvalues₀`; zero vector on non-Hermitian input, never used).
--   - $d_{TV}(a,b)=\tfrac12\sum_i|a_i-b_i|$ for $a,b\in\mathbb R^d$ (positionwise), and $d_{TV}(a_{\le k},b_{\le k})=\tfrac12\sum_{i\le k}|a_i-b_i|$ (`dTVTop`).
--   - $\|X\|_\infty$ (operator norm, Mathlib's $\ell^2$ operator norm), $\|X\|_1=\sum$ singular values, $\|X\|_2^2$, $D_{tr}(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$.
--   - Projectors ($\Pi^\dagger=\Pi=\Pi^2$), partial traces, and purifications $|\psi\rangle\in\mathbb C^d\otimes\mathbb C^r$ with $\mathrm{tr}_2|\psi\rangle\langle\psi|=\rho$.
--   - Ordered eigenbases $v$ of $A$ ($Av_i=\lambda_{i+1}(A)v_i$, orthonormal; ties arbitrary), $\Pi_{\le k}=\sum_{i\le k}|v_i\rangle\langle v_i|$ and $A_{\le k}=\sum_{i\le k}\lambda_i(A)|v_i\rangle\langle v_i|$.
--   - `copiesLaw E ρ`: the outcome law $B\mapsto\mathrm{tr}(E(B)\rho^{\otimes n})$ of a POVM $E$ on $(\mathbb C^d)^{\otimes n}$ with arbitrary measurable outcomes.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Section 3.1 and Section 1, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_42.hex_5f.Def_QAlgorithms_Defs_GeneralPOVMs
import Definitions.hex_92.hex_de.Def_QAlgorithms_Defs_GradientMethods
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-!
# Vectors, sorted spectra, `d_TV`, norms, top-`k` restrictions and the `n`-copy measurement model

Pelecanos, Spilecki, Tang, Wright, *The Keyl–Werner algorithm is not optimal for spectrum
estimation*, arXiv:2607.27117v1, Section 3.1 (p. 15), Section 1 (pp. 3–4) and the proof of
Proposition 5.10 (p. 45).

Operators on `ℂ^a` are matrices `Matrix a a ℂ` (the published `MixedCloning.Optimal.Op`); `|u⟩⟨u|`
is the published `MixedCloning.Optimal.pure u`. `n` copies of `ℂ^d` are indexed by
`Fin n → Fin d`, and `ρ^{⊗n}` is the published `QAlgorithms.piKron n ρ`.
-/

/-- `|v⟩` is a pure state (unit vector): `Σᵢ |vᵢ|² = 1`. -/
def IsUnitVec {a : Type} [Fintype a] (v : a → ℂ) : Prop := ∑ i, ‖v i‖ ^ 2 = 1

/-- `⟨w|M|w⟩`, real part (the paper applies it to Hermitian `M`, where it is real). -/
def expect {a : Type} [Fintype a] (M : Matrix a a ℂ) (w : a → ℂ) : ℝ :=
  (star w ⬝ᵥ (M *ᵥ w)).re

/-- `⟨v|M|w⟩` (a complex matrix element). -/
def braket {a : Type} [Fintype a] (v : a → ℂ) (M : Matrix a a ℂ) (w : a → ℂ) : ℂ :=
  star v ⬝ᵥ (M *ᵥ w)

/-- `tr(M)` for a Hermitian `M`, as a real number (the real part of the trace). -/
def rtr {a : Type} [Fintype a] (M : Matrix a a ℂ) : ℝ := M.trace.re

/-- **Sorted spectrum `spec(A) = (λ₁(A), …, λ_d(A))`** (Section 3.1, p. 15): the eigenvalues of a
Hermitian `A` listed in non-increasing order with multiplicity, `spec(A) i = λ_{i+1}(A)`.
Mathlib's `IsHermitian.eigenvalues₀` is this list (antitone, `eigenvalues₀_antitone`), reindexed
from `Fin (Fintype.card (Fin d))` to `Fin d`. On a non-Hermitian matrix, where the paper never
uses `spec`, the value is the zero vector. -/
def spec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Fin d → ℝ :=
  if h : A.IsHermitian then fun i => h.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)
  else 0

/-- **Total variation distance of two real vectors of the same length**,
`d_TV(a, b) = ½ Σᵢ |aᵢ − bᵢ|`, compared position by position (never defined in the paper; written
out in the proof of Proposition 5.10, p. 45, and in Eq. (35), p. 38). -/
def dTV {d : ℕ} (a b : Fin d → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ i, |a i - b i|

/-- `d_TV(a_{≤k}, b_{≤k})`: the total variation distance of the first `k` entries of two vectors
of length `d` (`spec(A)_{≤k}` is the list truncated to its top `k` entries, p. 15). For `k ≥ d`
it is `dTV a b`. -/
def dTVTop {d : ℕ} (k : ℕ) (a b : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), |a i - b i|

section norms
open scoped Matrix.Norms.L2Operator

/-- The operator norm `‖X‖_∞` (Schatten `∞`-norm, p. 15): the norm of `X` as an operator on
`ℓ²(a)` (Mathlib's `L2Operator` norm on matrices). -/
def opNorm {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) : ℝ := ‖X‖

end norms

/-- The trace norm `‖X‖₁` (Schatten `1`-norm, p. 15): the sum of the singular values of `X`, i.e.
of the square roots of the eigenvalues of `X†X`. -/
def traceNorm {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The Frobenius norm squared `‖X‖₂² = Σ_{ij} |X_{ij}|²` (p. 15). -/
def frobSq {a : Type} [Fintype a] (X : Matrix a a ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

/-- The trace distance `D_tr(ρ, σ) = ½ ‖ρ − σ‖₁` (Section 6, p. 46). -/
def traceDist {a : Type} [Fintype a] [DecidableEq a] (ρ σ : Matrix a a ℂ) : ℝ :=
  (1 / 2 : ℝ) * traceNorm (ρ - σ)

/-- `Π` is an orthogonal projector: `Π† = Π` and `Π² = Π`. -/
def IsProjector {a : Type} [Fintype a] (P : Matrix a a ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- The partial trace `tr₂` over the second register of `ℂ^a ⊗ ℂ^b`. -/
def ptrace2 {a b : Type} [Fintype b] (X : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  fun i j => ∑ z : b, X (i, z) (j, z)

/-- The partial trace `tr₁` over the first register of `ℂ^a ⊗ ℂ^b`. -/
def ptrace1 {a b : Type} [Fintype a] (X : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  fun i j => ∑ z : a, X (z, i) (z, j)

/-- `|ψ⟩ ∈ ℂ^d ⊗ ℂ^r` is a purification of `ρ`: `tr₂ |ψ⟩⟨ψ| = ρ` (Lemma 3.2, p. 17). Such a `ψ`
exists exactly when `rank ρ ≤ r`. -/
def IsPurification {d r : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) : Prop :=
  ptrace2 (pure ψ) = ρ

/-- `v₀, …, v_{d−1}` is an orthonormal eigenbasis of `A` ordered by non-increasing eigenvalue:
`A vᵢ = λ_{i+1}(A) vᵢ` with `λ` the sorted spectrum `spec A`. Ties may be settled arbitrarily
(p. 15): every such basis is admissible. -/
def IsOrderedEigenbasis {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) : Prop :=
  (∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ∧
    ∀ i, A *ᵥ v i = ((spec A i : ℝ) : ℂ) • v i

/-- The projector `Σ_{i ≤ k} |vᵢ⟩⟨vᵢ|` onto the top `k` eigenvectors (in the order of `v`). -/
def topProj {d : ℕ} (v : Fin d → Fin d → ℂ) (k : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), pure (v i)

/-- `A_{≤k} = Σ_{i ≤ k} λᵢ(A) |vᵢ⟩⟨vᵢ|` for an ordered eigenbasis `v` of `A` (p. 15). -/
def topPart {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), ((spec A i : ℝ) : ℂ) • pure (v i)

/-- **Outcome law of a measurement of `n` copies of `ρ`** (Section 1, pp. 3–4: an algorithm "given
`n` copies of `ρ`" performs a measurement of `ρ^{⊗n}` with arbitrary, possibly continuous outcomes,
followed by classical post-processing, which is absorbed into the POVM). For a POVM `E` on
`(ℂ^d)^{⊗n}` with outcomes in a measurable space `O`, the law `B ↦ tr(E(B) ρ^{⊗n})` (the published
`QAlgorithms.Measurements.bornLaw` at `ρ^{⊗n} = QAlgorithms.piKron n ρ`). The proof inside the
definition only shows that `ρ^{⊗n}` is a density matrix; it adds no hypothesis. -/
def copiesLaw {d n : ℕ} {O : Type*} [MeasurableSpace O]
    (E : QAlgorithms.Measurements.OperatorPOVM (Fin n → Fin d) O)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) : Measure O :=
  QAlgorithms.Measurements.bornLaw E (QAlgorithms.piKron n ρ) (by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
    refine ⟨?_, ?_⟩
    · have hk : QAlgorithms.piKron n ρ =
          (QAlgorithms.piKron n B)ᴴ * QAlgorithms.piKron n B := by
        ext x y
        simp only [QAlgorithms.piKron, hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [star_prod, ← Finset.prod_mul_distrib]
      rw [hk]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · have h2 := hρ.2
      simp only [Matrix.trace, Matrix.diag, QAlgorithms.piKron, Matrix.of_apply] at h2 ⊢
      rw [show (∑ x : Fin n → Fin d, ∏ i, ρ (x i) (x i)) = ∏ _i : Fin n, ∑ j, ρ j j from
        (Fintype.prod_sum (fun (_ : Fin n) (j : Fin d) => ρ j j)).symm, h2,
        Finset.prod_const_one])

end SpecBeyondKW


