-- Prove2me | Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
-- name    : AtomicOrbitalSim_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:56.733681+00:00
-- url     : https://prove2.me/theorems/c16f2158-adb3-5827-81cb-c48666e25e5c
-- title:
--   Separated and d-dimensional nuclear configurations, the decay property (2), atomic-orbital sets (Definition 1), the Gram matrix, $S^{-1/2}$ and Löwdin orbitals
-- statement:
--   Physical space is $\mathbb R^3$ (`EuclideanSpace ℝ (Fin 3)`) with the Euclidean norm $|\cdot|$ and Lebesgue measure; orbitals are real-valued.
--
--   - **Separation**: points $r_1,\dots,r_n$ of $\mathbb R^d$ are $\delta$-separated if $|r_I-r_J|\ge\delta$ for all $I\ne J$.
--   - **$d$-dimensional configuration**: nuclei $r_1,\dots,r_n\in\mathbb R^3$ whose affine span has dimension at most $d$.
--   - **$g_d(x)$** $=\log x$ if $d=1$ and $x^{(d-1)/d}$ if $d>1$ (the growth factor of Lemmas 9-11, 16).
--   - **Decay property (2)** of $f:\mathbb R^3\to\mathbb R$ around $c$ with parameters $\beta,\zeta$: for every $r\ne c$, $f$ is differentiable at $r$ and $|\nabla f(r)|\le\beta\zeta e^{-\zeta|r-c|}$.
--   - **Gram matrix** $S_{p,q}=\langle\chi_p|\chi_q\rangle=\int\chi_p\chi_q$.
--   - **Atomic-orbital set** (Definition 1) for nuclei $r_1,\dots,r_n$ with $L$ orbitals per nucleus and parameters $\beta,\zeta,A$: functions $\chi_{Ii}\in L^2(\mathbb R^3)$, $I\in[n]$, $i\in[L]$, with $\int\chi_{Ii}^2=1$, the decay property (2) around $r_I$, and $\lambda_{\min}(S)\ge A$ (3), written $\langle v,Sv\rangle\ge A\|v\|^2$ for all real $v$.
--   - **Inverse square root** $S^{-1/2}$ of a Hermitian matrix: the continuous functional calculus applied to $\lambda\mapsto\lambda^{-1/2}$.
--   - **Löwdin orbitals** $\phi_p=\sum_q(S^{-1/2})_{q,p}\,\chi_q$, $S$ the Gram matrix of $\chi$.
--
--   **Formalization Note** The separation $\delta>0$ and the positivity of $\beta,\zeta,A$ are hypotheses of each theorem rather than parts of `IsAtomicOrbitalSet`. Since $S$ is real symmetric, the quadratic-form bound is the eigenvalue bound $\lambda_{\min}(S)\ge A$. `invSqrt` uses $(\sqrt\lambda)^{-1}$, which is $\lambda^{-1/2}$ on the positive spectrum of a positive definite matrix.
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Definition 1 and Löwdin orthogonalization, pp. 2-3; Lemma 9, p. 9

import Mathlib

set_option autoImplicit false

open MeasureTheory

/-!
Nuclear configurations, atomic-orbital sets (Definition 1), the Gram matrix, the matrix inverse
square root and the Löwdin orbitals (Günther, Harrow, *Sublinear-Depth Quantum Simulation of
Electrons with Atomic Orbitals*, arXiv:2610.00950v1, pp. 2-3, 9, 11).

Space is `ℝ³ = EuclideanSpace ℝ (Fin 3)` with the Euclidean norm `|·|` and Lebesgue measure.
Orbitals are real-valued (p. 2: "real-valued orthonormal orbitals"); the `L²(ℝ³)` inner product is
`⟨χ|χ'⟩ = ∫ χ χ'`.
-/

namespace AtomicOrbitalSim

/-- Physical space `ℝ³` with the Euclidean norm and Lebesgue measure. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Minimal separation (Definition 1, p. 2; Definition 12, p. 11): the points `r_1, …, r_n` of a
Euclidean space satisfy `min_{I ≠ J} |r_I − r_J| ≥ δ`. -/
def IsSeparated {d n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Prop :=
  ∀ I J : Fin n, I ≠ J → δ ≤ ‖r I - r J‖

/-- A `d`-dimensional configuration of nuclei in `ℝ³` (Lemmas 9-11, pp. 9-10; p. 2). The paper does
not define the phrase; it is read as: the nuclei lie in an affine subspace of `ℝ³` of dimension at
most `d` (the dimension of the span of the differences `r_I − r_J`). -/
def IsDimConfig {n : ℕ} (d : ℕ) (r : Fin n → E3) : Prop :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range r)) ≤ d

/-- The growth factor of Lemmas 9-11 and 16: `g_d(x) = log x` if `d = 1` and `x^{(d−1)/d}` if
`d > 1`. -/
noncomputable def gd (d : ℕ) (x : ℝ) : ℝ :=
  if d = 1 then Real.log x else x ^ (((d : ℝ) - 1) / d)

/-- The exponential-decay property (2) of Definition 1 (p. 2) of a function `f : ℝ³ → ℝ` centred at
the nucleus `c`: for every `r ∈ ℝ³ \ {c}`, `f` is differentiable at `r` and
`|∇f(r)| ≤ β ζ e^{−ζ|r − c|}`. (Differentiability on `ℝ³ \ {c}` is implicit in (2).) -/
def HasDecay (f : E3 → ℝ) (c : E3) (β ζ : ℝ) : Prop :=
  ∀ x : E3, x ≠ c → DifferentiableAt ℝ f x ∧ ‖gradient f x‖ ≤ β * ζ * Real.exp (-ζ * ‖x - c‖)

/-- The Gram matrix `S_{p,q} = ⟨χ_p|χ_q⟩ = ∫ χ_p χ_q` of a finite family of real functions on
`ℝ³` (p. 2, (3)). For an atomic-orbital set the index is `p = (I, i) ∈ [n] × [L]`. -/
noncomputable def gram {ι : Type*} (χ : ι → E3 → ℝ) : Matrix ι ι ℝ :=
  fun p q => ∫ x, χ p x * χ q x

/-- An atomic-orbital set with `L` orbitals per nucleus (Definition 1, p. 2) for nuclei at
`r_1, …, r_n` with parameters `β, ζ, A`: functions `χ_{Ii} ∈ L²(ℝ³)`, `I ∈ [n]`, `i ∈ [L]`, that are
normalized (`∫ χ_{Ii}² = 1`), satisfy the decay property (2) around their own nucleus `r_I`, and whose
Gram matrix satisfies `λ_min(S) ≥ A` (3), written as `⟨v, S v⟩ ≥ A ‖v‖²` for every real vector `v`
(`S` is real symmetric, so this is the eigenvalue bound). The minimal separation `δ` and the
positivity `β, ζ, A > 0` are stated separately in each theorem. -/
def IsAtomicOrbitalSet {n L : ℕ} (r : Fin n → E3) (β ζ A : ℝ)
    (χ : Fin n × Fin L → E3 → ℝ) : Prop :=
  (∀ p, MemLp (χ p) 2) ∧
  (∀ p, ∫ x, χ p x ^ 2 = 1) ∧
  (∀ I i, HasDecay (χ (I, i)) (r I) β ζ) ∧
  (∀ v : Fin n × Fin L → ℝ, A * (v ⬝ᵥ v) ≤ v ⬝ᵥ (gram χ).mulVec v)

/-- The inverse square root `S^{−1/2}` of a Hermitian matrix (pp. 2-3, 11-12), by Mathlib's
continuous functional calculus applied to `λ ↦ λ^{−1/2}` (written `(√λ)⁻¹`). For a positive definite
`S` this is the inverse of the positive square root. -/
noncomputable def invSqrt {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (S : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) S

/-- The Löwdin orbitals (pp. 2-3): the change of basis `S^{−1/2}` applied to the family `χ`,
`ϕ_p = Σ_q (S^{−1/2})_{q,p} χ_q`, where `S` is the Gram matrix of `χ`. -/
noncomputable def lowdin {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → E3 → ℝ) :
    ι → E3 → ℝ :=
  fun p x => ∑ q, invSqrt (gram χ) q p * χ q x

end AtomicOrbitalSim


