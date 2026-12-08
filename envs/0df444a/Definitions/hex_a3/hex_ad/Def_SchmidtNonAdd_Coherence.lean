-- Prove2me | Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
-- name    : SchmidtNonAdd_Coherence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:33.540873+00:00
-- url     : https://prove2.me/theorems/a3ad1bde-f5ba-5220-986c-38002155a3ed
-- title:
--   Coherence number $r_c$, $\ell_1$ norm, dephasing $\Delta$, DIO, $\varphi_m$, $\omega_\alpha$, tensor powers, $C^{(0,\infty)}_{c,IO}$, $|\phi_k\rangle$ and $\rho_d$
-- statement:
--   A $d$-level system is $\mathbb C^\iota$ for a finite index set $\iota$, whose standard basis $\{|i\rangle\}$ is the **incoherent basis**; on $(\mathbb C^\iota)^{\otimes n}$ the incoherent basis is the product basis, indexed by $\iota^n$. A state is a positive semidefinite trace-one matrix; an operation $\mathbb C^\iota\to\mathbb C^\kappa$ is a CPTP map, given by a finite Kraus family $\sum_j E_j^\dagger E_j=I$ (input and output dimensions may differ).
--
--   - **Coherence rank of a vector** $\psi=\sum_i c_i|i\rangle$: $r_c(\psi)=\#\{i: c_i\neq0\}$.
--   - **Coherence number of a state** (Eq. (9)): $r_c(\rho)$ is the least $k$ such that $\rho=\sum_a|v_a\rangle\langle v_a|$ for finitely many vectors $v_a$ with $r_c(v_a)\le k$; equivalently $\min_{\{p_a,\psi_a\}}\max_a r_c(\psi_a)$ over pure-state ensembles of $\rho$.
--   - **$\ell_1$ coherence norm** (Eq. (14)): $\|\rho\|_{\ell_1}=\sum_{i\neq j}|\langle i|\rho|j\rangle|$.
--   - **Dephasing**: $\Delta(\rho)=\sum_i|i\rangle\langle i|\rho|i\rangle\langle i|$. A **DIO** map is a CPTP map $\Lambda$ with $\Lambda\circ\Delta=\Delta\circ\Lambda$ ($\Delta$ on the input, resp. output, space).
--   - **Maximally coherent state**: $\varphi_m=|\varphi_m\rangle\langle\varphi_m|$, $|\varphi_m\rangle=\frac1{\sqrt m}\sum_{i<m}|i\rangle$.
--   - **The qubit states** (Eq. (10)): $\omega_\alpha=\frac{1-\alpha}2 I+\alpha\varphi_2$.
--   - **Tensor power**: $\langle i|\rho^{\otimes n}|j\rangle=\prod_k\langle i_k|\rho|j_k\rangle$.
--   - **Regularized zero-error coherence cost** (Eq. (20)): $C^{(0,\infty)}_{c,IO}(\rho)=\lim_{n\to\infty}\frac1n\log_2 r_c(\rho^{\otimes n})$.
--   - **The vectors $|\phi_k\rangle$ and the state $\rho_d$** (Eqs. (28), (31)): for $k<d$, $|\phi_k\rangle=\frac1{\sqrt{d+1}}\big(|k\rangle+\sum_{j<d}e^{-2\pi i jk/d}|d+j\rangle\big)\in\mathbb C^{2d}$ and $\rho_d=\frac1d\sum_{k<d}|\phi_k\rangle\langle\phi_k|$.
--
--   **Formalization Note** The coherence number is an infimum over $\mathbb N$; it is the paper's value for every positive semidefinite matrix (a decomposition always exists) and is $0$ otherwise, a value no statement uses. The cost is defined with `limUnder`; every theorem that bounds it also asserts that the defining sequence converges. The $2d$ basis vectors of $\mathbb C^{2d}$ are indexed by two copies of $\{0,\dots,d-1\}$: the first copy is $|0\rangle,\dots,|d-1\rangle$, the second is $|d\rangle,\dots,|2d-1\rangle$. The printed "$|\varphi_m\rangle=\frac1{\sqrt m}=\sum$" is read as $\frac1{\sqrt m}\sum$.
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, pp. 2-5 (PDF pp. 2-5): Δ and DIO (pp. 2-3), Eq. (9), Eq. (10), Eq. (14), Eq. (20), Eqs. (28), (31)

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open Filter
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-!
# Coherence objects of Yue–Chitambar, arXiv:1808.10516v1 (pp. 2–5)

A `d`-dimensional system is `ℂ^ι` for a finite index type `ι` whose standard basis is the
incoherent basis `{|i⟩}` (p. 2); on a tensor power `ι^n = (Fin n → ι)` the incoherent basis is
the product basis. Operations are the published superoperators `QAlgorithms.Superop ι κ`
(plain maps `Matrix ι ι ℂ → Matrix κ κ ℂ`, so input and output dimensions may differ), and
`QAlgorithms.IsChannel` (a finite normalized Kraus family, i.e. CPTP in finite dimension).
States are `QAlgorithms.IsDensityMatrix` (positive semidefinite, trace one).
-/

/-- The rank-one operator `|v⟩⟨v|` of a (not necessarily normalized) vector `v ∈ ℂ^ι`. -/
def proj {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- `v` is a unit vector: `Σ_i |v_i|² = 1` (a pure state `|v⟩`). -/
def IsUnitVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : Prop :=
  ∑ i, ‖v i‖ ^ 2 = 1

/-- p. 3 (after Eq. (9)): the coherence number (coherence rank) `r_c(ψ)` of a vector, the number
of nonzero coordinates of `|ψ⟩ = Σ_i c_i |i⟩` in the incoherent basis. -/
def coherenceRankVec {ι : Type*} (v : ι → ℂ) : ℕ :=
  (Function.support v).ncard

/-- p. 3, Eq. (9): the coherence number of an operator `ρ`, the least `k` such that
`ρ = Σ_a |v_a⟩⟨v_a|` for finitely many (unnormalized) vectors `v_a`, each with at most `k`
nonzero coordinates. For a state this is `min over pure-state ensembles {p_a, ψ_a} of
max_a r_c(ψ_a)` (put `v_a = √p_a ψ_a`). The set is nonempty for every positive semidefinite
`ρ` (spectral decomposition); for other `ρ` the value is `0` and is never used. -/
def coherenceNumber {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℕ :=
  sInf {k : ℕ | ∃ (m : ℕ) (v : Fin m → ι → ℂ),
    (∀ a, coherenceRankVec (v a) ≤ k) ∧ ρ = ∑ a, proj (v a)}

/-- p. 3, Eq. (14): the `ℓ1` coherence norm `‖ρ‖_ℓ1 = Σ_{i ≠ j} |⟨i|ρ|j⟩|`. -/
def l1Norm {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖ρ p.1 p.2‖

/-- p. 2: the completely dephasing map `Δ(ρ) = Σ_i |i⟩⟨i| ρ |i⟩⟨i|` (diagonal part). -/
def dephase {ι : Type*} [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => ρ i i

/-- p. 3: a dephasing-covariant incoherent operation (DIO) from `ℂ^ι` to `ℂ^κ`: a CPTP map `Λ`
with `Λ ∘ Δ = Δ ∘ Λ` (`Δ` the dephasing on the input, resp. output, space). -/
def IsDIO {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Λ : QAlgorithms.Superop ι κ) : Prop :=
  QAlgorithms.IsChannel Λ ∧ ∀ X : Matrix ι ι ℂ, Λ (dephase X) = dephase (Λ X)

/-- p. 3 (after Eq. (8)): the `m`-dimensional maximally coherent state `φ_m = |φ_m⟩⟨φ_m|`,
`|φ_m⟩ = (1/√m) Σ_{i<m} |i⟩`. -/
def maxCoh (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  proj fun _ => ((1 / Real.sqrt m : ℝ) : ℂ)

/-- p. 3, Eq. (10): the qubit state `ω_α = ((1 − α)/2) I + α φ_2`. -/
def omega (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 - α) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (α : ℂ) • maxCoh 2

/-- p. 3 (Eq. (12)): the `n`-fold tensor power `ρ^{⊗n}` on `(ℂ^ι)^{⊗n} = ℂ^{ι^n}` in the product
basis, `⟨i|ρ^{⊗n}|j⟩ = Π_k ⟨i_k|ρ|j_k⟩`. -/
def tensorPow {ι : Type*} (ρ : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun i j => ∏ k, ρ (i k) (j k)

/-- p. 4, Eq. (20): the sequence `n ↦ (1/n) log₂ r_c(ρ^{⊗n})`. -/
def cohCostSeq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (n : ℕ) : ℝ :=
  Real.logb 2 (coherenceNumber (tensorPow ρ n)) / n

/-- p. 3, Eqs. (8)–(9), and p. 4, Eq. (20): the regularized zero-error IO coherence cost
`C^(0,∞)_{c,IO}(ρ) = lim_n (1/n) log₂ r_c(ρ^{⊗n})` (`limUnder`; the theorems that use it also
assert that the limit exists). -/
def regCoherenceCost {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  limUnder atTop (cohCostSeq ρ)

/-- p. 5, Eq. (28): `|ϕ_k⟩ = (d+1)^{−1/2} (|k⟩ + Σ_{j<d} e^{−2πi jk/d} |d + j⟩) ∈ ℂ^{2d}`,
`k < d`. The `2d` incoherent basis vectors `|0⟩, …, |d−1⟩, |d⟩, …, |2d−1⟩` are indexed by
`Fin d ⊕ Fin d`: `Sum.inl i ↔ |i⟩`, `Sum.inr j ↔ |d + j⟩`. -/
def phiK (d : ℕ) (k : Fin d) : Fin d ⊕ Fin d → ℂ
  | Sum.inl i => if i = k then ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) else 0
  | Sum.inr j => ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)

/-- p. 5, Eq. (31): `ρ_d = (1/d) Σ_{k<d} |ϕ_k⟩⟨ϕ_k|` on `ℂ^{2d}`. -/
def rhoD (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  ((1 / d : ℝ) : ℂ) • ∑ k : Fin d, proj (phiK d k)

end SchmidtNonAdd


