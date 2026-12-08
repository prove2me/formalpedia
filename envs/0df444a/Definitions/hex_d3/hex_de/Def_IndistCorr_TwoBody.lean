-- Prove2me | Definitions.hex_d3.hex_de.Def_IndistCorr_TwoBody
-- name    : IndistCorr_TwoBody
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:27.079922+00:00
-- url     : https://prove2.me/theorems/d3deb8a6-d6d6-54fa-a388-ca77d0015cfb
-- title:
--   Two qubits, two fermions in $\mathbb C^4$, two bosons in $\mathbb C^2$: coordinates, dualisation $D$, concurrences, $G$, $H$, $M$, magic bases
-- statement:
--   The three two-body systems of Section 3 (pp. 8-18).
--
--   **States.** A two-particle state is written in first quantization: $f^\dagger_if^\dagger_j|0\rangle\mapsto(|ij\rangle-|ji\rangle)/\sqrt2$ and $b^\dagger_ib^\dagger_j|0\rangle\mapsto(|ij\rangle+|ji\rangle)/\sqrt2$, so $|w\rangle=\sum_{ij}w_{ij}f^\dagger_if^\dagger_j|0\rangle\mapsto\sqrt2\,w$ and $|v\rangle\mapsto\sqrt2\,v$ (the induced inner product is $2\sum\bar w_{ij}w'_{ij}$). The full Hilbert space of each system gets coordinates in a fixed orthonormal basis: two qubits — $\mathbb C^2\otimes\mathbb C^2$ itself ($0=\uparrow$, $1=\downarrow$); two fermions with single-particle space $\mathbb C^4$ — the six vectors $f^\dagger_if^\dagger_j|0\rangle$, $i<j$, in lexicographic order; two bosons with single-particle space $\mathbb C^2$ — the ordered basis $\big(\tfrac1{\sqrt2}b^\dagger_1b^\dagger_1|0\rangle,\ b^\dagger_1b^\dagger_2|0\rangle,\ \tfrac1{\sqrt2}b^\dagger_2b^\dagger_2|0\rangle\big)$ of (29).
--
--   **Dualisation.** $D=MK$ in these coordinates: for qubits $M=(i\sigma^y)\otimes(i\sigma^y)$ (14); for fermions $M_{pq}=\langle e_p|De_q\rangle$ with $D$ the dual (15) $\tilde w_{ij}=\tfrac12\sum_{kl}\varepsilon_{ijkl}\bar w_{kl}$ (the operator $-U_{ph}K$ of (21)); for bosons $M_{pq}=\langle e_p|De_q\rangle$ with $D=RK$, $Rb^\dagger_aR^\dagger=\sum_b(-i\sigma^y)_{ba}b^\dagger_b$ (27)-(28), which is the matrix (29). The fermionic and bosonic concurrences are $C=|\langle\tilde\psi|\psi\rangle|$ ((16), (30)).
--
--   **Groups.** $G=SU(d)$, $d=[4,6,3]$; $H=[SU(2)\otimes SU(2),SU(4),SU(2)]$ in its $d$-dimensional representation ($U\otimes U$ restricted to the antisymmetric / symmetric subspace, i.e. $w\mapsto UwU^T$ (5), (8)); $M=\{U\in G:\langle(U\Psi_1)^\sim|U\Psi_2\rangle=\langle\tilde\Psi_1|\Psi_2\rangle\ \forall\Psi_1,\Psi_2\}$ (p. 17). A **magic basis** is an orthonormal basis of $D$-invariant vectors (the columns of a unitary $Q$ with $M\bar Q=Q$). `HasMagicDecomposition M H` is the statement of (42) for one system: in every magic basis every $U\in G$ is $V_1U_dV_2$ with $V_1,V_2\in H$ and $U_d\in G$ diagonal. `DualInvarianceIsLocal M H` is the statement of Section 3.4 for one system: $U\in M\iff UDU^\dagger=D$; in every magic basis $M=SO(d)$; and $M=H$.
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Sections 3.1-3.4, pp. 8-18, Eqs. (2)-(9), (11), (14)-(16), (20)-(31), (38)-(42)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic

/-!
# The three two-body systems of Section 3: coordinates, dualisation, concurrence, groups

K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, arXiv:quant-ph/0203060v1, Sections 3.1-3.4
(pp. 8-18), Eqs. (2)-(9), (11), (14)-(16), (20)-(31), (38)-(42).

**Encoding.** A two-particle state is written in first quantization as a vector of
`ℂⁿ ⊗ ℂⁿ` (functions `Fin n × Fin n → ℂ`): `f†ᵢ f†ⱼ|0⟩ ↦ (|ij⟩ − |ji⟩)/√2` and
`b†ᵢ b†ⱼ|0⟩ ↦ (|ij⟩ + |ji⟩)/√2`, so `|w⟩ = Σᵢⱼ wᵢⱼ f†ᵢ f†ⱼ|0⟩ ↦ √2 · w` (`fermFQ`) and
`|v⟩ ↦ √2 · v` (`bosFQ`); the induced inner product is `⟨w|w'⟩ = 2 Σ w̄ᵢⱼ w'ᵢⱼ`.
The full Hilbert space of each system is given coordinates in a fixed orthonormal basis:

* two qubits (`d = 4`): `ℂ² ⊗ ℂ²` itself, index `Fin 2 × Fin 2`, `0 = ↑`, `1 = ↓`;
* two fermions, single-particle space `ℂ⁴` (`d = 6`): the orthonormal basis
  `f†ᵢ f†ⱼ|0⟩`, `i < j`, in the order `(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)` (`fermBasis`);
* two bosons, single-particle space `ℂ²` (`d = 3`): the ordered basis of (29),
  `((1/√2) b†₁b†₁|0⟩, b†₁b†₂|0⟩, (1/√2) b†₂b†₂|0⟩)` (`bosBasis`).

In these coordinates the dualisation is `D = M K` (`K` = complex conjugation of coordinates):
`qubitDualMat` is `(iσʸ) ⊗ (iσʸ)` of (14); `fermDualMat` is the matrix of the dual (15)
`w̃ᵢⱼ = ½ Σₖₗ εᵢⱼₖₗ w̄ₖₗ` (equivalently `D = −U_ph K`, (21)); `bosDualMat` is the matrix of
`D = R K` with `R b†ₐ R† = Σ_b (−iσʸ)_{ba} b†_b` ((27)-(29)). Each is computed from the
first-quantized definition, `M_{pq} = ⟨e_p | D e_q⟩`.

The single-particle unitaries act on the full space by `fermRep U = U ⊗ U` and `bosRep U = U ⊗ U`
restricted to the antisymmetric / symmetric subspace (in the bases above), i.e. `w ↦ U w Uᵀ`
(5), (8); `G = SU(d)` and `H = [SU(2)⊗SU(2), SU(4), SU(2)]` in its `d`-dimensional
representation; `M` (the paper's invariance group, p. 17) is `dualInvGroup`.
-/

noncomputable section

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-! ### Two qubits -/

/-- The Pauli matrix `σʸ`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Two qubits: `D = ((iσʸ_A) ⊗ (iσʸ_B)) K`, Eq. (14). -/
def qubitDualMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Complex.I • sigmaY) ⊗ₖ (Complex.I • sigmaY)

/-- `H = SU(2) ⊗ SU(2)` acting on `ℂ² ⊗ ℂ²`. -/
def qubitLocal : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  {V | ∃ A ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ B ∈ specialUnitaryGroup (Fin 2) ℂ, V = A ⊗ₖ B}

/-! ### Two fermions with a four-dimensional single-particle space -/

/-- The ordered pairs `i < j` labelling the basis `f†ᵢ f†ⱼ|0⟩` (labels `0..3` for the paper's
`1..4`). -/
def fermPair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The orthonormal basis vector `f†ᵢ f†ⱼ|0⟩ = (|ij⟩ − |ji⟩)/√2` (`(i,j) = fermPair p`). -/
def fermBasis (p : Fin 6) : Fin 4 × Fin 4 → ℂ := fun x =>
  ((if x = fermPair p then 1 else 0) - (if x = (fermPair p).swap then 1 else 0)) /
    (Real.sqrt 2 : ℂ)

/-- First quantization of `|w⟩ = Σᵢⱼ wᵢⱼ f†ᵢ f†ⱼ|0⟩` for an antisymmetric `w`: the vector `√2 w`. -/
def fermFQ (w : Matrix (Fin 4) (Fin 4) ℂ) : Fin 4 × Fin 4 → ℂ := fun x =>
  (Real.sqrt 2 : ℂ) * w x.1 x.2

/-- Coordinates of `|w⟩` in the basis `fermBasis` (equal to `2 wᵢⱼ`, `i < j`). -/
def fermCoord (w : Matrix (Fin 4) (Fin 4) ℂ) : Fin 6 → ℂ := fun p =>
  star (fermBasis p) ⬝ᵥ fermFQ w

/-- The fermionic dual (15) in first quantization: `|w⟩ ↦ |w̃⟩`, `w̃ᵢⱼ = ½ Σₖₗ εᵢⱼₖₗ w̄ₖₗ`. -/
def fermDualFQ (ψ : Fin 4 × Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ := fun x =>
  (1 / 2 : ℂ) * ∑ k : Fin 4, ∑ l : Fin 4, (levi ![x.1, x.2, k, l] : ℂ) * star (ψ (k, l))

/-- The dualisation `D = −U_ph K` of (21) in the coordinates `fermBasis`: `D c = fermDualMat c̄`,
`(fermDualMat)_{pq} = ⟨e_p | D e_q⟩`. -/
def fermDualMat : Matrix (Fin 6) (Fin 6) ℂ := fun p q =>
  star (fermBasis p) ⬝ᵥ fermDualFQ (fermBasis q)

/-- The six-dimensional representation `U ↦ (U ⊗ U)|_{A(ℂ⁴⊗ℂ⁴)}` of the single-particle group
(`w ↦ U w Uᵀ`, (5)). -/
def fermRep (U : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℂ := fun p q =>
  star (fermBasis p) ⬝ᵥ ((U ⊗ₖ U) *ᵥ fermBasis q)

/-- `H = SU(4)` in its six-dimensional representation. -/
def fermLocal : Set (Matrix (Fin 6) (Fin 6) ℂ) := fermRep '' (specialUnitaryGroup (Fin 4) ℂ)

/-! ### Two bosons with a two-dimensional single-particle space -/

/-- The ordered orthonormal basis of (29): `(1/√2) b†₁b†₁|0⟩ = |11⟩`,
`b†₁b†₂|0⟩ = (|12⟩ + |21⟩)/√2`, `(1/√2) b†₂b†₂|0⟩ = |22⟩` (labels `0, 1` for `1, 2`). -/
def bosBasis : Fin 3 → Fin 2 × Fin 2 → ℂ :=
  ![fun x => if x = (0, 0) then 1 else 0,
    fun x => if x = (0, 1) ∨ x = (1, 0) then ((Real.sqrt 2 : ℂ))⁻¹ else 0,
    fun x => if x = (1, 1) then 1 else 0]

/-- First quantization of `|v⟩ = Σᵢⱼ vᵢⱼ b†ᵢ b†ⱼ|0⟩` for a symmetric `v`: the vector `√2 v`. -/
def bosFQ (v : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 × Fin 2 → ℂ := fun x =>
  (Real.sqrt 2 : ℂ) * v x.1 x.2

/-- Coordinates of `|v⟩` in the basis `bosBasis` (`(√2 A, 2B, √2 C)` for `v = [[A,B],[B,C]]`). -/
def bosCoord (v : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ := fun p =>
  star (bosBasis p) ⬝ᵥ bosFQ v

/-- The single-particle matrix `−iσʸ` of (28): `R b†ₐ R† = Σ_b (−iσʸ)_{ba} b†_b`. -/
def bosR : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • sigmaY

/-- The bosonic dualisation `D = R K` (27) in first quantization: `ψ ↦ (R ⊗ R) ψ̄`. -/
def bosDualFQ (ψ : Fin 2 × Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := (bosR ⊗ₖ bosR) *ᵥ star ψ

/-- The dualisation `D = R K` in the coordinates `bosBasis` (the matrix of (29)):
`(bosDualMat)_{pq} = ⟨e_p | D e_q⟩`. -/
def bosDualMat : Matrix (Fin 3) (Fin 3) ℂ := fun p q =>
  star (bosBasis p) ⬝ᵥ bosDualFQ (bosBasis q)

/-- The three-dimensional representation `U ↦ (U ⊗ U)|_{S(ℂ²⊗ℂ²)}` (`v ↦ U v Uᵀ`, (8)). -/
def bosRep (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun p q =>
  star (bosBasis p) ⬝ᵥ ((U ⊗ₖ U) *ᵥ bosBasis q)

/-- `H = SU(2)` in its three-dimensional representation. -/
def bosLocal : Set (Matrix (Fin 3) (Fin 3) ℂ) := bosRep '' (specialUnitaryGroup (Fin 2) ℂ)

/-! ### Concurrences, ρ̃, groups and magic bases -/

/-- Fermionic concurrence (16) of a coordinate vector: `C(|w⟩) = |⟨w̃|w⟩|`. -/
def fermConcurrence (c : Fin 6 → ℂ) : ℝ := concurrence fermDualMat c

/-- Bosonic concurrence (30) of a coordinate vector: `C(|v⟩) = |⟨ṽ|v⟩|`. -/
def bosConcurrence (c : Fin 3 → ℂ) : ℝ := concurrence bosDualMat c

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The invariance group `M` of the dualisation (p. 17): the `U ∈ G = SU(d)` with
`⟨(UΨ₁)~ | UΨ₂⟩ = ⟨Ψ̃₁ | Ψ₂⟩` for all `Ψ₁, Ψ₂`. -/
def dualInvGroup (M : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {U | U ∈ specialUnitaryGroup ι ℂ ∧
    ∀ x y : ι → ℂ, dualPairing M (U *ᵥ x) (U *ᵥ y) = dualPairing M x y}

/-- A magic basis for `D = M K`: an orthonormal basis (the columns `χⱼ` of the unitary `Q`) of
`D`-invariant vectors, `D χⱼ = M χ̄ⱼ = χⱼ`. -/
def IsMagicBasis (M Q : Matrix ι ι ℂ) : Prop :=
  Q ∈ unitaryGroup ι ℂ ∧ M * Q.map (starRingEnd ℂ) = Q

/-- Eq. (42) for one system: in every magic basis `Q`, every `U ∈ G = SU(d)` is
`U = V₁ U_d V₂` with `V₁, V₂ ∈ H` and `U_d ∈ G` diagonal (all matrices written in the basis `Q`,
i.e. `Q† U Q = (Q† V₁ Q) U_d (Q† V₂ Q)`). -/
def HasMagicDecomposition (M : Matrix ι ι ℂ) (H : Set (Matrix ι ι ℂ)) : Prop :=
  ∀ Q, IsMagicBasis M Q → ∀ U ∈ specialUnitaryGroup ι ℂ,
    ∃ V₁ ∈ H, ∃ V₂ ∈ H, ∃ d : ι → ℂ, diagonal d ∈ specialUnitaryGroup ι ℂ ∧
      Qᴴ * U * Q = (Qᴴ * V₁ * Q) * diagonal d * (Qᴴ * V₂ * Q)

/-- Section 3.4 for one system (p. 17): (40) `U ∈ M ⟺ U D U† = D`, i.e. `U M_D Uᵀ = M_D` for
`D = M_D K`; in every magic basis `M` consists exactly of the real orthogonal matrices of
determinant one (`M = SO(d)`, (41)); and `M = H`. -/
def DualInvarianceIsLocal (M : Matrix ι ι ℂ) (H : Set (Matrix ι ι ℂ)) : Prop :=
  (∀ U ∈ specialUnitaryGroup ι ℂ, U ∈ dualInvGroup M ↔ U * M * Uᵀ = M) ∧
  (∀ Q, IsMagicBasis M Q → ∀ U ∈ specialUnitaryGroup ι ℂ,
    (U ∈ dualInvGroup M ↔
      ∃ O ∈ specialOrthogonalGroup ι ℝ, Qᴴ * U * Q = O.map (algebraMap ℝ ℂ))) ∧
  dualInvGroup M = H

end IndistCorr


