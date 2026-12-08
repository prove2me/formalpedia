-- Prove2me | Definitions.hex_31.hex_54.Def_EntPurification_Basic
-- name    : EntPurification_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:21.81562+00:00
-- url     : https://prove2.me/theorems/31545c70-aa6f-5a93-8aa0-2b89b4afab0e
-- title:
--   Basic objects: entropies, the Bures distance $D=2\sqrt{1-F}$, trace norm, tensor powers, local channels, POVMs, Bell states, Pauli channels, Werner states
-- statement:
--   Systems are finite index types; a bipartite operator on $H_A\otimes H_B$ is a matrix indexed by $A\times B$, a vector is a function $A\times B\to\mathbb C$.
--
--   * $|\psi\rangle\langle\psi|$ (`proj`), unit vectors, the marginals $\rho_A=\mathrm{Tr}_B\rho$, $\rho_B=\mathrm{Tr}_A\rho$ (published partial traces), the von Neumann entropy $S$ in bits (published), and the entanglement $E(\psi)=S(\mathrm{Tr}_A|\psi\rangle\langle\psi|)$ of a pure state.
--   * $\eta(x)=-x\log_2x$, the Shannon entropy $H(p)=\sum_x\eta(p_x)$, probability vectors.
--   * The square-root fidelity $F(\rho,\rho')=\mathrm{Tr}\sqrt{\rho^{1/2}\rho'\rho^{1/2}}$ and the paper's Bures distance $D(\rho,\rho')=2\sqrt{1-F(\rho,\rho')}$ (p. 1), matrix square roots by the continuous functional calculus; the trace norm $\|M\|_1=\mathrm{Tr}\sqrt{M^\dagger M}$.
--   * The tensor power $\rho^{\otimes n}$ as a bipartite operator on $(\mathrm{Fin}\,n\to A)\times(\mathrm{Fin}\,n\to B)$ (Alice's copies on Alice's side), and the same for vectors.
--   * Local channels $(N\otimes\mathrm{id})$, $(\mathrm{id}\otimes N)$, $(\Lambda_A\otimes\Lambda_B)$ for Kraus-form channels, and POVMs.
--   * Two qubits: Pauli matrices $\sigma_0=1,\sigma_1=X,\sigma_2=Y,\sigma_3=Z$; $|\Psi_0\rangle=(|00\rangle+|11\rangle)/\sqrt2$, $|\Psi_i\rangle=(1\otimes\sigma_i)|\Psi_0\rangle$; the singlet $|\Psi^-\rangle=(|01\rangle-|10\rangle)/\sqrt2$; Bell-diagonal states $\sum_ip_i|\Psi_i\rangle\langle\Psi_i|$ (Eq. (37)); the Pauli channel $\Lambda_\rho(X)=\sum_ip_i\sigma_iX\sigma_i$ (Eq. (38)); Werner states (Eq. (44)); $\lambda$, the sum of the two largest $p_i$; Example 2's state $\tfrac12(|\Psi_0\rangle\langle\Psi_0|+|\Psi_1\rangle\langle\Psi_1|)$ with the printed $|\Psi_1\rangle=(|00\rangle-|11\rangle)/\sqrt2$; basis states $|xy\rangle$.
--
--   **Formalization Note** The order of the Pauli matrices is fixed here; the paper fixes none and every formula it states is symmetric in $\Psi_1,\Psi_2,\Psi_3$.
-- source:
--   arXiv:quant-ph/0202044v3, Sec. I (p. 1), Def. 1 (p. 2), Eqs. (30), (37)-(38), (44) (pp. 6, 8-9), Example 2 (p. 8)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Sec. I (p. 1), Sec. II (p. 2), Sec. IV (p. 8): the basic
finite-dimensional objects of the paper.

A system is a finite type; a bipartite operator on `H_A ⊗ H_B` is a matrix indexed by `A × B`
(Mathlib's Kronecker convention `⊗ₖ`). Vectors are functions `X → ℂ`. Density matrices are the
published `WildeQIT.IsDensityOperator` (positive semidefinite, trace one), partial traces the
published `WildeQIT.partialTraceRight/Left`, channels (TCP maps) the published Kraus-form
`WildeQIT.QChannel`, the von Neumann entropy the published `ShadowTomography.QuantumLB.vnEntropy`
(bits, `0 log 0 = 0`) and the binary entropy the published `WildeQIT.binaryEntropy` (bits).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace EntPurification

open WildeQIT

/-- `|ψ⟩⟨ψ|` for a vector `ψ : X → ℂ` (not necessarily normalized). -/
def proj {X : Type} (ψ : X → ℂ) : Matrix X X ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- `ψ` is a unit vector: `∑ᵢ |ψᵢ|² = 1`. -/
def IsUnitVec {X : Type} [Fintype X] (ψ : X → ℂ) : Prop :=
  ∑ i, ‖ψ i‖ ^ 2 = 1

/-- Alice's marginal `ρ_A = Tr_B ρ`. -/
def margA {A B : Type} [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  partialTraceRight ρ

/-- Bob's marginal `ρ_B = Tr_A ρ`. -/
def margB {A B : Type} [Fintype A] (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  partialTraceLeft ρ

/-- The von Neumann entropy `S(ρ) = −Tr ρ log₂ ρ` (bits), the published
`ShadowTomography.QuantumLB.vnEntropy`. -/
noncomputable abbrev S {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy ρ

/-- The entanglement `E(ψ) = S(Tr_A |ψ⟩⟨ψ|)` of a pure bipartite state `ψ` (bits). -/
noncomputable def entanglement {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (ψ : A × B → ℂ) : ℝ :=
  S (margB (proj ψ))

/-- `η(x) = −x log₂ x` (p. 6), with `η(0) = 0`. -/
noncomputable def eta (x : ℝ) : ℝ := -(x * Real.logb 2 x)

/-- Shannon entropy in bits `H(p) = −∑ₓ p(x) log₂ p(x)` of a function `p : X → ℝ`
(`0 log 0 = 0`). -/
noncomputable def shannon {X : Type} [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x, eta (p x)

/-- `p` is a probability vector. -/
def IsProbVec {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Matrix square root, through the continuous functional calculus (`√` of the eigenvalues of a
self-adjoint matrix). Applied only to positive semidefinite matrices. -/
noncomputable def msqrt {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    Matrix X X ℂ :=
  cfc Real.sqrt M

/-- The square-root fidelity `F(ρ, ρ') = Tr √(ρ^{1/2} ρ' ρ^{1/2})` (p. 1). -/
noncomputable def fidelity {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Matrix X X ℂ) : ℝ :=
  (msqrt (msqrt ρ * σ * msqrt ρ)).trace.re

/-- The paper's Bures distance `D(ρ, ρ') = 2 √(1 − F(ρ, ρ'))` (p. 1; factor `2` as printed). -/
noncomputable def bures {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Matrix X X ℂ) : ℝ :=
  2 * Real.sqrt (1 - fidelity ρ σ)

/-- The (unnormalized) trace norm `‖M‖₁ = Tr |M| = Tr √(M† M)` (p. 6). -/
noncomputable def traceNorm {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) : ℝ :=
  (msqrt (Mᴴ * M)).trace.re

/-- `n`-fold tensor power `ρ^{⊗n}` of a bipartite operator, as a bipartite operator with all of
Alice's copies on Alice's side: indexed by `(Fin n → A) × (Fin n → B)`, entries
`∏ᵢ ρ_{(xᵢ,yᵢ),(x'ᵢ,y'ᵢ)}`. -/
def tensorPow {A B : Type} (ρ : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  Matrix.of fun xy xy' => ∏ i, ρ (xy.1 i, xy.2 i) (xy'.1 i, xy'.2 i)

/-- `n`-fold tensor power of a bipartite vector, Alice's copies grouped on Alice's side. -/
def vecPow {A B : Type} (ψ : A × B → ℂ) (n : ℕ) : (Fin n → A) × (Fin n → B) → ℂ :=
  fun xy => ∏ i, ψ (xy.1 i, xy.2 i)

/-- Local channel on Alice's side, `(N ⊗ id_B)(X) = ∑ₖ (Kₖ ⊗ 1) X (Kₖ ⊗ 1)†`. -/
noncomputable def chanA {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [Fintype B]
    [DecidableEq B] (N : QChannel A A') (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A' × B) (A' × B) ℂ :=
  ∑ k, (N.K k ⊗ₖ (1 : Matrix B B ℂ)) * X * (N.K k ⊗ₖ (1 : Matrix B B ℂ))ᴴ

/-- Local channel on Bob's side, `(id_A ⊗ N)(X) = ∑ₖ (1 ⊗ Kₖ) X (1 ⊗ Kₖ)†`. -/
noncomputable def chanB {A B B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] (N : QChannel B B') (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B') (A × B') ℂ :=
  ∑ k, ((1 : Matrix A A ℂ) ⊗ₖ N.K k) * X * ((1 : Matrix A A ℂ) ⊗ₖ N.K k)ᴴ

/-- Product of local channels, `(Λ_A ⊗ Λ_B)(X)`. -/
noncomputable def chanAB {A A' B B' : Type} [Fintype A] [DecidableEq A] [Fintype A']
    [Fintype B] [DecidableEq B] [Fintype B'] (NA : QChannel A A') (NB : QChannel B B')
    (X : Matrix (A × B) (A × B) ℂ) : Matrix (A' × B') (A' × B') ℂ :=
  ∑ k, ∑ l, (NA.K k ⊗ₖ NB.K l) * X * (NA.K k ⊗ₖ NB.K l)ᴴ

/-- A POVM with outcome set `O`: positive semidefinite effects summing to the identity. -/
def IsPOVM {O X : Type} [Fintype O] [Fintype X] [DecidableEq X] (M : O → Matrix X X ℂ) : Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-! ### Two-qubit objects (Sec. I, p. 1; Sec. IV.A, p. 8; Example 2, p. 8) -/

/-- The Pauli matrices `σ₀ = 1, σ₁ = X, σ₂ = Y, σ₃ = Z` (this fixed order is an encoding; the
paper fixes none). -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- `|Ψ₀⟩ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def bell0 : Fin 2 × Fin 2 → ℂ :=
  fun xy => if xy.1 = xy.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- The four Bell states `|Ψᵢ⟩ = (1 ⊗ σᵢ)|Ψ₀⟩` (Sec. IV.A, Eq. (37)). -/
noncomputable def bell (i : Fin 4) : Fin 2 × Fin 2 → ℂ :=
  fun xy => ∑ y', pauli i xy.2 y' * bell0 (xy.1, y')

/-- The singlet `|Ψ⁻⟩ = (|01⟩ − |10⟩)/√2` (p. 1). -/
noncomputable def singlet : Fin 2 × Fin 2 → ℂ :=
  fun xy => if xy.1 = 0 ∧ xy.2 = 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if xy.1 = 1 ∧ xy.2 = 0 then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Bell-diagonal state `ρ_Bell = ∑ᵢ pᵢ |Ψᵢ⟩⟨Ψᵢ|` (Eq. (37)). -/
noncomputable def bellDiag (p : Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i, ((p i : ℝ) : ℂ) • proj (bell i)

/-- The Pauli channel `Λ_ρ(X) = ∑ᵢ pᵢ σᵢ X σᵢ` (Eq. (38)), as a linear map. -/
noncomputable def pauliChannel (p : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, ((p i : ℝ) : ℂ) • (pauli i * X * pauli i)

/-- The two-qubit Werner state `ρ_W = e |Ψ₀⟩⟨Ψ₀| + ((1 − e)/3) ∑_{i=1}^{3} |Ψᵢ⟩⟨Ψᵢ|`
(Eq. (44)). -/
noncomputable def werner (e : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bellDiag (fun i => if i = 0 then e else (1 - e) / 3)

/-- `λ`, the sum of the two largest of `p₀, …, p₃` (Eq. (43)): the largest `pᵢ + pⱼ`, `i ≠ j`. -/
noncomputable def twoLargestSum (p : Fin 4 → ℝ) : ℝ :=
  ⨆ ij : {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}, p ij.1.1 + p ij.1.2

/-- Example 2's state: the equal mixture of `|Ψ₀⟩ = (|00⟩+|11⟩)/√2` and the printed
`|Ψ₁⟩ = (|00⟩−|11⟩)/√2` (p. 8). -/
noncomputable def example2State : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • proj bell0 +
    (1 / 2 : ℂ) • proj (fun xy : Fin 2 × Fin 2 =>
      if xy.1 = xy.2 then (if xy.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
        else -((1 / Real.sqrt 2 : ℝ) : ℂ)) else 0)

/-- The computational basis vector `|xy⟩` of two qubits. -/
def ket2 (x y : Fin 2) : Fin 2 × Fin 2 → ℂ :=
  fun xy => if xy = (x, y) then 1 else 0

end EntPurification


