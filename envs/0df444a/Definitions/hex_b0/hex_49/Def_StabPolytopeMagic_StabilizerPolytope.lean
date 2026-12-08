-- Prove2me | Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope
-- name    : StabPolytopeMagic_StabilizerPolytope
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:21.26917+00:00
-- url     : https://prove2.me/theorems/b049ee9e-5d6a-5759-ad67-ebdba4e21123
-- title:
--   Pauli strings, $\mathrm{STAB}_n$, $K_n$, $\widetilde K_n$, $\Lambda_n$, $Q_d$, $a_*$ and the normalized Pauli norm $\mathcal D$
-- statement:
--   Let $n$ be the number of qubits and $d=2^n$. Operators are $d\times d$ complex matrices indexed by bit strings.
--
--   - **Pauli strings:** $P_\sigma=\sigma_1\otimes\cdots\otimes\sigma_n$ with $\sigma_i\in\{I,X,Y,Z\}$ (phase $+1$, Hermitian), $4^n$ of them.
--   - **Pure stabilizer states:** unit vectors $|\phi\rangle$ fixed by a commuting subgroup of the signed Pauli group not containing $-I$, of order $2^n$. $\mathcal S_n$ is the set of their projectors $|\phi\rangle\langle\phi|$.
--   - **Stabilizer polytope** (Eq. (1)): $\mathrm{STAB}_n=\mathrm{conv}\,\mathcal S_n$. States outside it are *magic*.
--   - **Ambient space $H_0$:** the real $(d^2-1)$-dimensional space of traceless Hermitian operators with the Hilbert–Schmidt inner product $\langle X,Y\rangle=\mathrm{Tr}(XY)$. It is identified with $\mathbb R^{d^2-1}$ by the normalized Pauli coordinates $X\mapsto(\mathrm{Tr}(P_\sigma X)/\sqrt d)_{\sigma\ne I}$, which form a linear isometry.
--   - **Centred polytope:** $K_n=\mathrm{STAB}_n-I/d\subseteq H_0$. The **symmetrized body** is $\widetilde K_n=\mathrm{conv}(K_n\cup -K_n)$.
--   - **Stabilizer-positive polytope** (Eq. (A1)): $\Lambda_n=\{A=A^\dagger:\ \mathrm{Tr}A=1,\ \mathrm{Tr}(A\sigma)\ge0\ \forall\sigma\in\mathcal S_n\}$, and $Q_d=\max_{A\in\Lambda_n}\mathrm{Tr}(A^2)$.
--   - $a_*=1/2.181847=0.458327\cdots$ (Eq. (4)), an exact rational number.
--   - **Normalized Pauli norm** (Eq. (13)): $\mathcal D(\rho)=\frac1d\sum_{P\in\{I,X,Y,Z\}^{\otimes n}}|\mathrm{Tr}(P\rho)|$, the identity included.
--
--   **Formalization Note** Pure stabilizer states, Pauli strings and $|\psi\rangle\langle\psi|$ are the published `QAlgorithms` definitions (`IsStabilizerState`, `pauliOps`, `pureDensity`). $K_n$ and $\widetilde K_n$ are subsets of $\mathbb R^{d^2-1}$ (the images under the Pauli coordinates). $Q_d$ is written as a real `sSup` (`Q n`). $\Lambda_n$ is compact, so the supremum is the maximum; its boundedness is part of Eq. (A12). Traces of products of Hermitian matrices are real; the definitions take real parts.
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Sec. II, Eq. (1), p. 2; Eq. (4), p. 2; Eq. (13), p. 4; Appendices preamble and Eq. (A1), p. 7

import Definitions.hex_77.hex_3d.Def_QAlgorithms_Defs_StabilizerLearning
import Definitions.hex_7e.hex_fe.Def_StabPolytopeMagic_ConvexGeometry

/-!
The stabilizer polytope and its centred, symmetrized and dual versions (Z. Liu and Z.-W. Liu,
*On the geometry, typicality, and detectability of quantum magic*, arXiv:2609.03944v3:
Sec. II, Eq. (1), p. 2; Eq. (4), p. 2; Eq. (13), p. 4; App. A, Eq. (A1), p. 7; App. intro, p. 7).

Conventions.
* `n` qubits, `d = 2^n`; operators are `d × d` complex matrices indexed by bit strings
  `QAlgorithms.Qubits n = Fin n → Bool` (published definition layer `QAlgorithms_Defs_Basic`).
* Pure stabilizer states are the published `QAlgorithms.IsStabilizerState` (a unit vector fixed by
  a commuting subgroup of the signed Pauli group, not containing `−I`, of order `2^n`); their
  projectors are `QAlgorithms.pureDensity ψ = |ψ⟩⟨ψ|`. Pauli strings `P_σ = σ₁ ⊗ ⋯ ⊗ σ_n`,
  `σᵢ ∈ {I, X, Y, Z}`, are the published `QAlgorithms.pauliOps` (phase `+1`, Hermitian).
* The ambient space of all geometry is `H₀`, the real `(d² − 1)`-dimensional space of traceless
  Hermitian operators with the Hilbert–Schmidt inner product `⟨X, Y⟩ = Tr(XY)` (p. 2). It is
  identified with `Coord n = EuclideanSpace ℝ {σ // σ ≠ I^{⊗n}}` by the normalized Pauli
  coordinates `X ↦ (Tr(P_σ X)/√d)_{σ ≠ I}` (`pauliCoord`), a linear isometry of `H₀` onto
  `Coord n` (Pauli orthogonality `Tr(P_σ P_τ) = d δ_{στ}`). Balls, inradius, polar, gauge,
  volume radius, Gaussian vectors and facets of subsets of `H₀` are those of their images.
-/

namespace StabPolytopeMagic

open Matrix

/-- `n`-qubit operators: complex `2^n × 2^n` matrices indexed by bit strings. -/
abbrev Mat (n : ℕ) := Matrix (QAlgorithms.Qubits n) (QAlgorithms.Qubits n) ℂ

/-- Single-qubit Pauli labels `I, X, Y, Z`. -/
abbrev PauliLabel := QAlgorithms.Stabilizer.Pauli

/-- The Pauli string `P_σ = σ(0) ⊗ ⋯ ⊗ σ(n−1)` with phase `+1` (p. 4: `{I, X, Y, Z}^{⊗n}`). -/
noncomputable def pauli {n : ℕ} (σ : Fin n → PauliLabel) : Mat n :=
  QAlgorithms.pauliOps σ

/-- The set `S_n` of pure `n`-qubit stabilizer-state projectors `|φ⟩⟨φ|` (p. 2; App. A, p. 7). -/
def pureStabStates (n : ℕ) : Set (Mat n) :=
  {P | ∃ ψ, QAlgorithms.IsStabilizerState ψ ∧ P = QAlgorithms.pureDensity ψ}

/-- The stabilizer polytope, Eq. (1), p. 2: `STAB_n = conv{|φ⟩⟨φ| : |φ⟩ a stabilizer state}`.
States outside `STAB_n` are magic. -/
def STAB (n : ℕ) : Set (Mat n) :=
  convexHull ℝ (pureStabStates n)

/-- The maximally mixed state `I/d`, `d = 2^n`. -/
noncomputable def maxMixed (n : ℕ) : Mat n :=
  ((2 : ℂ) ^ n)⁻¹ • (1 : Mat n)

/-- Labels of the nonidentity Pauli strings (`4^n − 1 = d² − 1` of them). -/
abbrev PauliIdx (n : ℕ) := {σ : Fin n → PauliLabel // σ ≠ fun _ => QAlgorithms.Stabilizer.Pauli.I}

/-- The paper's ambient space `H₀` in normalized Pauli coordinates: `ℝ^{d² − 1}` with the
Euclidean structure (see the module docstring). -/
abbrev Coord (n : ℕ) := EuclideanSpace ℝ (PauliIdx n)

/-- Normalized Pauli coordinates `X ↦ (Re Tr(P_σ X)/√d)_{σ ≠ I}`. On traceless Hermitian `X` the
traces are real and the map is a linear isometry of `(H₀, ‖·‖_HS)` onto `Coord n`. -/
noncomputable def pauliCoord (n : ℕ) (X : Mat n) : Coord n :=
  WithLp.toLp 2 fun σ => (trace (pauli σ.1 * X)).re / Real.sqrt (2 ^ n)

/-- The centred stabilizer polytope `K_n = STAB_n − I/d` (p. 2), as a subset of `H₀` (in Pauli
coordinates). -/
def K (n : ℕ) : Set (Coord n) :=
  pauliCoord n '' ((fun ρ => ρ - maxMixed n) '' STAB n)

/-- The symmetrized body `K̃_n = conv(K_n ∪ −K_n)` (App. intro, p. 7). -/
def Ktilde (n : ℕ) : Set (Coord n) :=
  convexHull ℝ (K n ∪ -K n)

/-- The trace-one stabilizer-positive polytope, Eq. (A1), p. 7:
`Λ_n = {A = A† : Tr A = 1, Tr(Aσ) ≥ 0 for all σ ∈ S_n}`. -/
def Lambda (n : ℕ) : Set (Mat n) :=
  {A | A.IsHermitian ∧ A.trace = 1 ∧ ∀ σ ∈ pureStabStates n, 0 ≤ (trace (A * σ)).re}

/-- `Q_d = max_{A ∈ Λ_n} Tr(A²)` (p. 7), written as a supremum (`Λ_n` is compact, so it is
attained; boundedness is asserted where it is used, Eq. (A12)). -/
noncomputable def Q (n : ℕ) : ℝ :=
  sSup {q : ℝ | ∃ A ∈ Lambda n, q = (trace (A * A)).re}

/-- `a∗ := 1/2.181847 = 0.458327⋯`, Eq. (4), p. 2 (an exact rational number). -/
noncomputable def aStar : ℝ := 1 / 2.181847

/-- The normalized Pauli norm, Eq. (13), p. 4: `D(ρ) = (1/d) Σ_{P ∈ {I,X,Y,Z}^{⊗n}} |Tr(Pρ)|`,
the identity included. -/
noncomputable def paulinorm (n : ℕ) (ρ : Mat n) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → PauliLabel, ‖trace (pauli σ * ρ)‖

end StabPolytopeMagic


