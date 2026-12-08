-- Prove2me | Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
-- name    : FullyConnectedAreaLaw_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:36.485195+00:00
-- url     : https://prove2.me/theorems/7c06955a-781a-5ef1-a342-d415a1a803b5
-- title:
--   Qudit systems: vectors, operator norm, supports, reduced states, entanglement and Rényi entropies, Schmidt rank
-- statement:
--   Qudit system on the site set $\Lambda=\{1,\dots,n\}$, local dimension $d$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (SI p. 1).
--
--   1. Vectors are amplitude functions on configurations $x\in\{0,\dots,d-1\}^n$, with $\langle\psi,\varphi\rangle=\sum_x\overline{\psi(x)}\varphi(x)$, $\|\psi\|=\langle\psi,\psi\rangle^{1/2}$, $\langle\psi|A|\psi\rangle$; operators are matrices in the computational basis; $\|A\|$ is the operator (spectral) norm.
--   2. $O$ is supported on $Z\subseteq\Lambda$ if $O=o_Z\otimes 1_{Z^c}$ (Eq. (S.2)); $u_i=u\otimes1_{i^c}$ is a single-site operator on site $i$.
--   3. $\rho_A=\mathrm{tr}_B|\psi\rangle\langle\psi|$ for $A\subseteq\Lambda$, $B=\Lambda\setminus A$; $\rho_i$ is the single-site reduced state as a $d\times d$ matrix.
--   4. $S_{A,B}(|\psi\rangle)=-\mathrm{tr}(\rho_A\log\rho_A)$ (Eq. (S.12)), with the published von Neumann entropy; $S^{(\alpha)}_{A,B}(|\psi\rangle)=(1-\alpha)^{-1}\log\mathrm{tr}(\rho_A^\alpha)$ (Eq. (S.183)), $\rho_A^\alpha$ by functional calculus.
--   5. $\mathrm{SR}_{A|B}(|\psi\rangle)$ is the rank of the coefficient matrix $(\psi(a,b))_{a,b}$ across $A|B$ (Corollary 5).
--
--   **Formalization Note** Natural logarithm throughout (the paper's $\log$; its bounds (S.41)-(S.42) use $\log d$ with base $e$).
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Supplementary Note 1, Eqs. (S.1)-(S.2), (S.12), SI pp. 1-2 (PDF 12-13); Eq. (S.183), SI p. 20 (PDF 31); Corollary 5, SI p. 21 (PDF 32)

import Mathlib
import Definitions.hex_62.hex_97.Def_StationarityTest_Supplement_Entropy

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

/-!
# Qudit systems on `n` sites: vectors, operators, supports, reduced states, entropies

D. Kim and T. Kuwahara, *Quantum complexity and generalized area law in fully connected models*,
arXiv:2411.02140v3, Supplementary Note 1, SI pp. 1-2 (PDF 12-13), Eqs. (S.1)-(S.2), (S.12);
Eq. (S.183), SI p. 20 (PDF 31); Corollary 5, SI p. 21 (PDF 32) (Schmidt rank).

**Formalization Note.** The site set `Λ` is `Fin n`; a site carries `ℂ^d` with computational basis
`Fin d`. The Hilbert space `ℋ = (ℂ^d)^{⊗n}` is the space of functions on configurations
`Fin n → Fin d`; operators are complex matrices indexed by configurations. Vectors carry the
Euclidean norm and the inner product `⟨ψ, φ⟩ = Σ_x conj(ψ x) φ x`; operator norms are L2 operator
(spectral) norms. The von Neumann entropy is the published
`StationarityTest.Supplement.vnEntropy` (natural logarithm, `0 log 0 = 0`).
-/

open Classical

/-- Computational-basis configurations of `n` qudits of local dimension `d`. -/
abbrev Cfg (n d : ℕ) := Fin n → Fin d

/-- Vectors of `ℋ = (ℂ^d)^{⊗n}` (unnormalized), as amplitude functions. -/
abbrev Vec (n d : ℕ) := Cfg n d → ℂ

/-- Operators on `ℋ = (ℂ^d)^{⊗n}`, as matrices in the computational basis. -/
abbrev Op (n d : ℕ) := Matrix (Cfg n d) (Cfg n d) ℂ

/-- Inner product `⟨ψ, φ⟩ = Σ_x conj(ψ x) φ x` (antilinear in the first slot). -/
def inner {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) : ℂ := ∑ x, star (ψ x) * φ x

/-- Euclidean norm `‖ψ‖ = (Σ_x |ψ x|²)^{1/2}`. -/
def vnorm {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ := Real.sqrt (∑ x, Complex.normSq (ψ x))

/-- Expectation value `⟨ψ|A|ψ⟩`. -/
def expect {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ := inner ψ (A *ᵥ ψ)

/-- The L2 operator norm `‖A‖` (largest singular value). -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

/-- The rank-one operator `|ψ⟩⟨φ|`. -/
def ketbra {ι : Type*} (ψ φ : ι → ℂ) : Matrix ι ι ℂ := fun x y => ψ x * star (φ y)

/-- `O` is supported on `Z ⊆ Λ` (Eq. (S.2)): `O = o_Z ⊗ 1_{Z^c}` for an operator `o_Z` on the
qudits of `Z`. -/
def IsSupportedOn {n d : ℕ} (O : Op n d) (Z : Finset (Fin n)) : Prop :=
  ∃ oZ : Matrix (↥Z → Fin d) (↥Z → Fin d) ℂ, ∀ x y : Cfg n d,
    O x y = if (∀ i, i ∉ Z → x i = y i) then oZ (fun i => x i) (fun i => y i) else 0

/-- The operator `u_i ⊗ 1_{i^c}`: a single-site operator `u` acting on site `i`. -/
def siteOp {n d : ℕ} (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) : Op n d :=
  fun x y => if (∀ j, j ≠ i → x j = y j) then u (x i) (y i) else 0

/-- The configuration whose sites in `A` read `a` and whose sites in `Aᶜ` read `b`. -/
def glue {n d : ℕ} (A : Finset (Fin n)) (a : ↥A → Fin d) (b : ↥(Aᶜ) → Fin d) : Cfg n d :=
  fun i => if h : i ∈ A then a ⟨i, h⟩ else b ⟨i, Finset.mem_compl.mpr h⟩

/-- The configuration reading `s` at site `i` and `b` on `i^c = Λ ∖ {i}`. -/
def glue1 {n d : ℕ} (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) : Cfg n d :=
  fun j => if h : j = i then s else b ⟨j, h⟩

/-- The reduced state `ρ_A = tr_B |ψ⟩⟨ψ|` on `A`, `B = Λ ∖ A`:
`(ρ_A)_{a a'} = Σ_b ψ(a, b) conj(ψ(a', b))`. -/
def reducedState {n d : ℕ} (ψ : Vec n d) (A : Finset (Fin n)) :
    Matrix (↥A → Fin d) (↥A → Fin d) ℂ :=
  Matrix.of fun a a' => ∑ b : ↥(Aᶜ) → Fin d, ψ (glue A a b) * star (ψ (glue A a' b))

/-- The single-site reduced state `ρ_i = tr_{i^c} |ψ⟩⟨ψ|` as a `d × d` matrix:
`(ρ_i)_{s t} = Σ_{b} ψ(s, b) conj(ψ(t, b))`, `b` a configuration of `i^c`. -/
def siteState {n d : ℕ} (ψ : Vec n d) (i : Fin n) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun s t => ∑ b : {j : Fin n // j ≠ i} → Fin d, ψ (glue1 i s b) * star (ψ (glue1 i t b))

/-- The entanglement entropy `S_{A,B}(|ψ⟩) = −tr(ρ_A log ρ_A)` (Eq. (S.12)), natural logarithm,
with the published von Neumann entropy. -/
def entEntropy {n d : ℕ} (ψ : Vec n d) (A : Finset (Fin n)) : ℝ :=
  StationarityTest.Supplement.vnEntropy (reducedState ψ A)

/-- `tr(ρ^α)` for a Hermitian matrix `ρ`, by the continuous functional calculus (`x ↦ x^α`, real
power; a zero eigenvalue contributes `0` for `α ≠ 0`). -/
def traceRpow {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ) (ρ : Matrix ι ι ℂ) : ℝ :=
  (cfc (fun x : ℝ => x ^ α) ρ).trace.re

/-- The Rényi entanglement `S^{(α)}_{A,B}(|ψ⟩) = (1 − α)^{-1} log tr(ρ_A^α)` (Eq. (S.183)),
natural logarithm. -/
def renyiEntropy {n d : ℕ} (α : ℝ) (ψ : Vec n d) (A : Finset (Fin n)) : ℝ :=
  (1 / (1 - α)) * Real.log (traceRpow α (reducedState ψ A))

/-- The coefficient matrix of `ψ` reshaped across `A | Λ ∖ A`: rows are configurations of `A`,
columns configurations of `Aᶜ`. -/
def coeffMatrix {n d : ℕ} (ψ : Vec n d) (A : Finset (Fin n)) :
    Matrix (↥A → Fin d) (↥(Aᶜ) → Fin d) ℂ :=
  Matrix.of fun a b => ψ (glue A a b)

/-- The Schmidt rank `SR_{A|B}(|ψ⟩)` across `A | Λ ∖ A`: the rank of the coefficient matrix
(the number of nonzero Schmidt coefficients). -/
def schmidtRank {n d : ℕ} (ψ : Vec n d) (A : Finset (Fin n)) : ℕ :=
  (coeffMatrix ψ A).rank

end FullyConnectedAreaLaw


