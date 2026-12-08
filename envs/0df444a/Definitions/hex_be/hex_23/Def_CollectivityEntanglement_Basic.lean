-- Prove2me | Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic
-- name    : CollectivityEntanglement_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:00.779482+00:00
-- url     : https://prove2.me/theorems/be236b1f-4263-5a3d-89f4-5042fd979f32
-- title:
--   Many-site Hilbert spaces, reduced states, entanglement entropy, ground states and gaps
-- statement:
--   Sites $\iota$ with local dimensions $d_i$; vectors and operators on $\bigotimes_i\mathbb C^{d_i}$ as functions/matrices on configurations; inner product, norm, L2 operator norm, variance $\mathrm{Var}_\psi(A)=\langle A^2\rangle-\langle A\rangle^2$; the eigenvalues in increasing order (with multiplicity), $E_0$, $E_1$, $\lambda_{\max}$; top eigenvectors; a gapped nondegenerate ground state ($\|\Omega\|=1$, $H\Omega=E\Omega$, $H-E\ge\Delta(1-|\Omega\rangle\langle\Omega|)$, Eq. (S.13)); ground vectors; coisometries $VV^\dagger=1$, $V^\dagger V=P$ (Eq. (S.145)); support of an operator; one-site and product operators; reduced states $\rho_A=\mathrm{Tr}_{A^c}|\psi\rangle\langle\psi|$, one-site states $\rho_i$; the entanglement entropy $S_A(|\psi\rangle)=S(\rho_A)$ (Eqs. (S.15)-(S.16)) with the published von Neumann entropy (natural log); the bipartite entropy on a product $\kappa_A\times\kappa_B$; the Shannon entropy $H(p)=-\sum p_j\log p_j$.
--
--   **Formalization Note** The eigenvalues are the real parts of the roots of the characteristic polynomial; for the Hermitian matrices to which they are applied these are the eigenvalues counted with multiplicity.
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 1 B, Eqs. (S.13), (S.15)-(S.16), p. 3-4 (PDF 18-19); Lemma 6, Eq. (S.147), p. 17 (PDF 32)

import Mathlib
import Definitions.hex_62.hex_97.Def_StationarityTest_Supplement_Entropy

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# Many-site Hilbert spaces with site-dependent local dimensions

D. Kim and T. Kuwahara, *Collectivity limits quantum entanglement*, arXiv:2609.36113v2,
Supplementary Note 1 A-B, pp. 2-4 (PDF 17-19), Eqs. (S.2), (S.13), (S.15)-(S.16); Note 4 A,
Eq. (S.232), p. 27 (PDF 42) (effective sites of arbitrary dimension); Lemma 6, Eq. (S.147),
p. 17 (PDF 32) (`E₀`, `E₁`).

**Formalization Note.** A system is a finite set of sites `ι`; site `i` carries `ℂ^{dims i}` with
computational basis `Fin (dims i)`. The Hilbert space `⊗_i ℂ^{dims i}` is the space of functions on
configurations `(i : ι) → Fin (dims i)`; operators are complex matrices indexed by configurations
(the tensor product of local operators is the matrix whose entries are products of local
entries). Microscopic sites have `dims i = d`; effective sites of the renormalization group have
the dimensions of their retained spaces. Vectors carry the Euclidean norm, operators the L2
operator norm. The von Neumann entropy is the published
`StationarityTest.Supplement.vnEntropy` (natural logarithm, `0 log 0 = 0`). The eigenvalues of a
matrix, counted with multiplicity and listed in increasing order, are the real parts of the roots
of its characteristic polynomial; for a Hermitian matrix these are its eigenvalues, so `E₀`, `E₁`
and the largest eigenvalue `λ_max` below are the usual ones.
-/

open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Computational-basis configurations of the sites `ι`, site `i` with local dimension `dims i`. -/
abbrev Cfg (dims : ι → ℕ) := (i : ι) → Fin (dims i)

/-- Configurations of the sites of a subset `Z` of `ι`. -/
abbrev CfgOn (dims : ι → ℕ) (Z : Finset ι) := (i : ↥Z) → Fin (dims i)

/-- Vectors of `⊗_i ℂ^{dims i}` (unnormalized). -/
abbrev Vec (dims : ι → ℕ) := Cfg dims → ℂ

/-- Operators on `⊗_i ℂ^{dims i}`. -/
abbrev Op (dims : ι → ℕ) := Matrix (Cfg dims) (Cfg dims) ℂ

/-- Inner product `⟨ψ, φ⟩ = Σ_x conj(ψ x) φ x`. -/
def inner {κ : Type*} [Fintype κ] (ψ φ : κ → ℂ) : ℂ := ∑ x, star (ψ x) * φ x

/-- Euclidean norm `‖ψ‖`. -/
def vnorm {κ : Type*} [Fintype κ] (ψ : κ → ℂ) : ℝ := Real.sqrt (∑ x, Complex.normSq (ψ x))

/-- Expectation value `⟨ψ|A|ψ⟩`. -/
def expect {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) (ψ : κ → ℂ) : ℂ := inner ψ (A *ᵥ ψ)

/-- The L2 operator norm `‖A‖` (largest singular value) of a square matrix. -/
def opNorm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) A‖

/-- The rank-one operator `|ψ⟩⟨φ|`. -/
def ketbra {κ : Type*} (ψ φ : κ → ℂ) : Matrix κ κ ℂ := fun x y => ψ x * star (φ y)

/-- The variance `Var_ψ(A) = ⟨ψ|A²|ψ⟩ − ⟨ψ|A|ψ⟩²` of a Hermitian `A` (real part; both terms are
real for Hermitian `A`). -/
def variance {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) (ψ : κ → ℂ) : ℝ :=
  (expect (A * A) ψ).re - (expect A ψ).re ^ 2

/-- The eigenvalues of a square matrix, with multiplicity, in increasing order (real parts of the
roots of the characteristic polynomial). -/
def specAsc {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : List ℝ :=
  ((A.charpoly.roots).map Complex.re).sort (· ≤ ·)

/-- The lowest eigenvalue `E₀(A)`. -/
def E0 {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : ℝ := (specAsc A).getD 0 0

/-- The second lowest eigenvalue `E₁(A)`, counted with multiplicity. -/
def E1 {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : ℝ := (specAsc A).getD 1 0

/-- The largest eigenvalue `λ_max(A)`. -/
def lamMax {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : ℝ :=
  (specAsc A).getLast?.getD 0

/-- `e` is a normalized eigenvector of `ρ` for its largest eigenvalue (a "top eigenvector"). -/
def IsTopEigvec {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Matrix κ κ ℂ) (e : κ → ℂ) : Prop :=
  vnorm e = 1 ∧ ρ *ᵥ e = ((lamMax ρ : ℝ) : ℂ) • e

/-- `Ω` is a nondegenerate ground state of `H` with ground energy `E` and spectral gap at least
`Δ` (Eq. (S.13)): `‖Ω‖ = 1`, `HΩ = EΩ`, and `⟨ψ, (H − E)ψ⟩ ≥ Δ‖ψ‖²` for all `ψ ⊥ Ω`, i.e.
`H − E·1 ≥ Δ(1 − |Ω⟩⟨Ω|)`. With `Δ > 0` this says that the ground state is unique and the gap is at
least `Δ`. -/
def IsGappedGroundState {κ : Type*} [Fintype κ] [DecidableEq κ] (H : Matrix κ κ ℂ) (Ω : κ → ℂ)
    (E Δ : ℝ) : Prop :=
  vnorm Ω = 1 ∧ H *ᵥ Ω = (E : ℂ) • Ω ∧
  ∀ ψ : κ → ℂ, inner Ω ψ = 0 → Δ * vnorm ψ ^ 2 ≤ (expect (H - (E : ℂ) • (1 : Matrix κ κ ℂ)) ψ).re

/-- `ψ` is a normalized ground state of the Hermitian `H`: a unit eigenvector for the lowest
eigenvalue `E₀(H)` (degenerate ground spaces allowed). -/
def IsGroundVec {κ : Type*} [Fintype κ] [DecidableEq κ] (H : Matrix κ κ ℂ) (ψ : κ → ℂ) : Prop :=
  vnorm ψ = 1 ∧ H *ᵥ ψ = ((E0 H : ℝ) : ℂ) • ψ

/-- `V` is a coisometry onto its target with `V†V = P`: `VV† = 1`, `V†V = P` (Eq. (S.145)). -/
def IsCoisometryOnto {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (V : Matrix τ κ ℂ) (P : Matrix κ κ ℂ) : Prop :=
  V * Vᴴ = 1 ∧ Vᴴ * V = P

/-- `P` is an orthogonal projection. -/
def IsOrthProj {κ : Type*} [Fintype κ] (P : Matrix κ κ ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- The configuration whose sites in `Z` read `a` and whose other sites read `b`. -/
def glue {dims : ι → ℕ} (Z : Finset ι) (a : CfgOn dims Z) (b : CfgOn dims Zᶜ) : Cfg dims :=
  fun i => if h : i ∈ Z then a ⟨i, h⟩ else b ⟨i, Finset.mem_compl.mpr h⟩

/-- Restriction of a configuration to `Z`. -/
def restrict {dims : ι → ℕ} (Z : Finset ι) (x : Cfg dims) : CfgOn dims Z := fun i => x i

/-- `O` is supported on `Z ⊆ ι` (Eq. (S.2) of the companion setting): `O = o_Z ⊗ 1_{Z^c}` for an
operator `o_Z` on the sites of `Z`. -/
def IsSupportedOn {dims : ι → ℕ} (O : Op dims) (Z : Finset ι) : Prop :=
  ∃ oZ : Matrix (CfgOn dims Z) (CfgOn dims Z) ℂ, ∀ x y : Cfg dims,
    O x y = if (∀ i, i ∉ Z → x i = y i) then oZ (restrict Z x) (restrict Z y) else 0

/-- The operator `u_i ⊗ 1_{i^c}`: a one-site operator `u` acting on site `i`. -/
def siteOp {dims : ι → ℕ} (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) : Op dims :=
  fun x y => if (∀ j, j ≠ i → x j = y j) then u (x i) (y i) else 0

/-- The tensor product `⊗_i A_i` of one-site operators. -/
def prodOp {dims : ι → ℕ} (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) : Op dims :=
  fun x y => ∏ i, A i (x i) (y i)

/-- The product vector `⊗_i e_i`. -/
def prodVec {dims : ι → ℕ} (e : (i : ι) → Fin (dims i) → ℂ) : Vec dims := fun x => ∏ i, e i (x i)

/-- The reduced state `ρ_A = Tr_{A^c} |ψ⟩⟨ψ|` on the sites of `A` (Eq. (S.16)):
`(ρ_A)_{a a'} = Σ_b ψ(a, b) conj(ψ(a', b))`. -/
def reducedState {dims : ι → ℕ} (ψ : Vec dims) (A : Finset ι) :
    Matrix (CfgOn dims A) (CfgOn dims A) ℂ :=
  Matrix.of fun a a' => ∑ b : CfgOn dims Aᶜ, ψ (glue A a b) * star (ψ (glue A a' b))

/-- The configuration reading `s` at site `i` and `b` on `i^c = ι ∖ {i}`. -/
def glue1 {dims : ι → ℕ} (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    Cfg dims :=
  fun j => if h : j = i then h ▸ s else b ⟨j, h⟩

/-- The one-site reduced state `ρ_i = Tr_{i^c} |ψ⟩⟨ψ|` as a `dims i × dims i` matrix. -/
def siteState {dims : ι → ℕ} (ψ : Vec dims) (i : ι) : Matrix (Fin (dims i)) (Fin (dims i)) ℂ :=
  Matrix.of fun s t => ∑ b : (j : {j : ι // j ≠ i}) → Fin (dims j),
    ψ (glue1 i s b) * star (ψ (glue1 i t b))

/-- The entanglement entropy `S_A(|ψ⟩) = S(Tr_{A^c}|ψ⟩⟨ψ|)` (Eqs. (S.15)-(S.16)), natural logarithm,
with the published von Neumann entropy. -/
def entEntropy {dims : ι → ℕ} (ψ : Vec dims) (A : Finset ι) : ℝ :=
  StationarityTest.Supplement.vnEntropy (reducedState ψ A)

/-- The Shannon entropy `H(p) = −Σ_j p_j log p_j` (natural logarithm, `0 log 0 = 0`). -/
def shannon {κ : Type*} [Fintype κ] (p : κ → ℝ) : ℝ := ∑ j, Real.negMulLog (p j)

/-- The reduced state on the first factor of a vector on a product `κA × κB`:
`(ρ_A)_{a a'} = Σ_b ψ(a,b) conj(ψ(a',b))`. -/
def bipReduced {κA κB : Type*} [Fintype κB] (ψ : κA × κB → ℂ) : Matrix κA κA ℂ :=
  Matrix.of fun a a' => ∑ b, ψ (a, b) * star (ψ (a', b))

/-- The entanglement entropy `S_A(|ψ⟩)` of a vector on a product `κA × κB` across `A | B`. -/
def bipEntropy {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] (ψ : κA × κB → ℂ) : ℝ :=
  StationarityTest.Supplement.vnEntropy (bipReduced ψ)

end CollectivityEntanglement


