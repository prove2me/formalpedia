-- Prove2me | Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
-- name    : SampMinEnt_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:15.29517+00:00
-- url     : https://prove2.me/theorems/8a0fa09a-b7b1-58ae-8f31-65d0a2d5837c
-- title:
--   Finite-dimensional systems: Loewner order, partial traces, $\mathrm{id}_A\otimes\sigma_B$, supports, functional calculus, trace norm, classical (cq) operators
-- statement:
--   Standing conventions of Section 5.1 (p. 15). A system is a finite set $\iota$ with Hilbert space $\mathbb C^\iota$ and its standard basis; operators are complex $\iota\times\iota$ matrices, and $AB$ is indexed by $a\times b$.
--
--   - **Loewner order** $A\le B$: $B-A$ is positive semidefinite. Omitted identities: $\rho_{AB}\le\sigma_B$ means $\rho_{AB}\le\mathrm{id}_A\otimes\sigma_B$ (`idTensor`).
--   - $|v\rangle\langle v|$ for any (unnormalised) vector $v$; partial traces $\operatorname{tr}_A$ (`ptraceLeft`) and $\operatorname{tr}_B$ (`ptraceRight`); regrouping $A(BC)\to(AB)C$ (`assocL`).
--   - $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (`SuppLE`): $\ker\sigma\subseteq\ker\rho$ (the support of a Hermitian operator is the orthogonal complement of its kernel).
--   - Spectral projector of a Hermitian $M$ onto the eigenvalues in a set $I$ (`specProj`, functional calculus of the indicator of $I$); the support projector $\mathrm{id}_{\operatorname{supp}M}$; $M^{1/2}$; $M^{-1/2}$ from the generalised inverse (footnote 12: eigenvalue $\lambda^{-1/2}$ on the eigenspace of $\lambda>0$, $0$ on the kernel); $\lambda_{\max}(M)=\min\{t: M\le t\,\mathrm{id}\}$.
--   - Trace norm $\|A\|=\operatorname{tr}\sqrt{A^\dagger A}$ (p. 17), **not halved**.
--   - Projectors (Hermitian idempotents), subnormalised states ($\rho\ge0$, $\operatorname{tr}\rho\le1$), states ($\rho\ge0$, $\operatorname{tr}\rho=1$).
--   - $\rho_{AE}$ **classical on $A$** (p. 16): $\rho_{AE}=\sum_a|a\rangle\langle a|\otimes\rho^a_E$, i.e. all entries with different $A$ labels vanish.
--   - $\rho_{f(A)E}=\sum_a|f(a)\rangle\langle f(a)|\otimes\rho^a_E$ (`pushClassical`), the completely mixed state $\mathrm{id}/|A|$, $\|v\|^2$, $\langle u|v\rangle$.
--
--   **Formalization Note** `specProj`, `sqrtOp`, `invSqrt` use Mathlib's continuous functional calculus; a finite spectrum makes every function continuous on it. On a non-Hermitian argument they return $0$ (never used: they are applied to nonnegative or Hermitian operators only). `lamMax` is an infimum of a nonempty set bounded below for Hermitian $M$. No other junk values.
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Section 5.1, p. 15; footnotes 12, 14 (p. 16); p. 17 (trace norm); Lemma B.2 (projectors)

import Mathlib

open Matrix
open scoped ComplexOrder

/-!
König, Renner, *Sampling of min-entropy relative to quantum knowledge*, arXiv:0712.4291v1,
Section 5.1, p. 15: "Throughout, we consider nonnegative operators acting on finite-dimensional
Hilbert spaces (or systems) H_A, H_B, … and their tensor products. … we will write operator
inequalities such as ρ_AB ≤ σ_B … By this inequality, we simply mean ρ_AB ≤ id_A ⊗ σ_B";
footnote 12 (generalised inverse), footnote 14 (support of ρ_B inside the support of σ_B),
p. 16 ("classical on A"), p. 17 (‖A‖ = tr √(A†A)), Lemma B.2 (projectors, supports).

A system is a finite type `ι`; its Hilbert space is `ι → ℂ` with the standard basis, an operator
is a matrix `Matrix ι ι ℂ`, and a composite system `AB` is the product type `a × b`.
-/

namespace SampMinEnt

variable {ι a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b]

/-- Loewner order: `A ≤ B` means `B − A` is nonnegative (positive semidefinite). -/
def LoewnerLE (A B : Matrix ι ι ℂ) : Prop := (B - A).PosSemidef

/-- The rank-one operator `|v⟩⟨v|` of a (not necessarily normalized) vector `v`. -/
def proj (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)

/-- Partial trace over the first factor: `tr_A ρ_AB`. -/
def ptraceLeft (M : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun i j => ∑ x, M (x, i) (x, j)

/-- Partial trace over the second factor: `tr_B ρ_AB`. -/
def ptraceRight (M : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∑ y, M (i, y) (j, y)

/-- Regrouping an operator on `A ⊗ (B ⊗ C)` as an operator on `(A ⊗ B) ⊗ C`. -/
def assocL {c : Type} (M : Matrix (a × (b × c)) (a × (b × c)) ℂ) : Matrix ((a × b) × c) ((a × b) × c) ℂ :=
  M.submatrix (Equiv.prodAssoc a b c) (Equiv.prodAssoc a b c)

/-- `id_A ⊗ σ_B` (the omitted-identity convention of p. 15). -/
def idTensor (σ : Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix a a ℂ) σ

/-- `supp ρ ⊆ supp σ`, written through kernels: every vector annihilated by `σ` is annihilated
by `ρ` (for Hermitian operators the support is the orthogonal complement of the kernel). -/
def SuppLE (ρ σ : Matrix ι ι ℂ) : Prop := ∀ v : ι → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- Spectral projector of a Hermitian operator `M` onto the eigenvalues in `I`
(continuous functional calculus of the indicator of `I`; a finite spectrum makes every function
continuous on it). -/
noncomputable def specProj (M : Matrix ι ι ℂ) (I : Set ℝ) : Matrix ι ι ℂ :=
  cfc (I.indicator (fun _ => (1 : ℝ))) M

/-- Projector onto the support of a nonnegative operator: `id_{supp(M)}`. -/
noncomputable def suppProj (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := specProj M {t | t ≠ 0}

/-- The square root `M^{1/2}` of a nonnegative operator. -/
noncomputable def sqrtOp (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc Real.sqrt M

/-- `M^{−1/2} := √(M^{−1})` with `M^{−1}` the generalised inverse (footnote 12): eigenvalue
`λ^{−1/2}` on the eigenspace of each eigenvalue `λ > 0`, and `0` on the null space. -/
noncomputable def invSqrt (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => if 0 < t then (Real.sqrt t)⁻¹ else 0) M

/-- Largest eigenvalue of a Hermitian operator, `λ_max(M) = min{λ : M ≤ λ · id}`. -/
noncomputable def lamMax (M : Matrix ι ι ℂ) : ℝ :=
  sInf {t : ℝ | LoewnerLE M (t • (1 : Matrix ι ι ℂ))}

/-- The trace norm (`L1`-norm) `‖A‖ = tr √(A†A)` (p. 17), not halved. -/
noncomputable def traceNorm (M : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (cfc Real.sqrt (Mᴴ * M))).re

/-- An orthogonal projector: Hermitian and idempotent. -/
def IsProj (P : Matrix ι ι ℂ) : Prop := Pᴴ = P ∧ P * P = P

/-- A subnormalised state: nonnegative with trace at most one. -/
def IsSubnormalized (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ (Matrix.trace ρ).re ≤ 1

/-- A (normalised) state: nonnegative with trace one. -/
def IsDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- `ρ_AE` is classical on `A` relative to the standard basis `{|a⟩}` of `H_A` (p. 16):
`ρ_AE = Σ_a |a⟩⟨a| ⊗ ρ^a_E`, i.e. every off-diagonal block in `A` vanishes. -/
def IsClassicalOn (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∀ x x' : a, ∀ y y' : b, x ≠ x' → ρ (x, y) (x', y') = 0

/-- Squared norm `⟨v|v⟩ = tr |v⟩⟨v|` of a vector. -/
noncomputable def normSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- Inner product `⟨u|v⟩`. -/
def inner (u v : ι → ℂ) : ℂ := star u ⬝ᵥ v

/-- Applying a function `f` to the classical register of a state classical on `A`:
`ρ_{f(A)E} = Σ_a |f(a)⟩⟨f(a)| ⊗ ρ^a_E`. -/
def pushClassical {a' : Type} [DecidableEq a'] (f : a → a') (ρ : Matrix (a × b) (a × b) ℂ) :
    Matrix (a' × b) (a' × b) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then ∑ x ∈ Finset.univ.filter (fun x => f x = p.1), ρ (x, p.2) (x, q.2) else 0

/-- The completely mixed state `ρ_{U_A} = id_A / |A|`. -/
noncomputable def mixedState (a : Type) [Fintype a] [DecidableEq a] : Matrix a a ℂ :=
  ((Fintype.card a : ℂ)⁻¹) • (1 : Matrix a a ℂ)

end SampMinEnt


