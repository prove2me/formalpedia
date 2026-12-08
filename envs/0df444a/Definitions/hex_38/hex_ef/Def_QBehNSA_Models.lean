-- Prove2me | Definitions.hex_38.hex_ef.Def_QBehNSA_Models
-- name    : QBehNSA_Models
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:46.069674+00:00
-- url     : https://prove2.me/theorems/38ef5e7e-0398-5b4d-a1da-5e652a687a2d
-- title:
--   Behaviors and the quantum models $\mathcal C_q$, $\mathcal C_{qa}$, $\mathcal C_{qc}$; synchronous behaviors
-- statement:
--   A **behavior** with input sets $X,Y$ and $m_A,m_B$ outputs is a real vector $p=(p(a,b\mid i,j))$; the main scenario has four inputs and two outputs per party ($\mathbb R^{64}$).
--
--   1. $\mathcal C_q$: all $p(a,b\mid i,j)=\operatorname{Tr}[\rho(E^a_i\otimes G^b_j)]$ with arbitrary finite local dimensions $d_A,d_B$, a density matrix $\rho$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ and POVMs $(E^a_i)_a$, $(G^b_j)_b$ (Eq. (1)/(S1)).
--   2. $\mathcal C_{qa}=\overline{\mathcal C_q}$, the Euclidean closure.
--   3. $\mathcal C_{qc}$ (binary outputs): all $p(a,b\mid i,j)=\langle\psi,A^a_iB^b_j\psi\rangle$ with $\psi$ a unit vector of a complex Hilbert space, $A_i,B_j$ orthogonal projections (selfadjoint idempotents) with $A_iB_j=B_jA_i$, $A^1_i=A_i$, $A^0_i=I-A_i$, $B^1_j=B_j$, $B^0_j=I-B_j$. No same-party commutation, no dimension or separability assumption.
--   4. For more outputs (Corollary S16), the commuting model with projection-valued measures $E^a_i$, $G^b_j$ ($\sum_aE^a_i=I$, $\sum_bG^b_j=I$) commuting across parties and $p(a,b\mid i,j)=\langle\psi,E^a_iG^b_j\psi\rangle$.
--   5. A binary behavior is **synchronous** if $p(1,0\mid i,i)=p(0,1\mid i,i)=0$ for every $i$; the synchronous sector is $\mathcal C^{\mathrm{sync}}_t(n,2)=\mathcal C_t(n,n;2,2)\cap\{\text{synchronous}\}$ for $t\in\{q,qa,qc\}$.
--
--   **Formalization Note** Density matrices and POVMs are the published `WildeQIT.IsDensityOperator` and `FuchsVdGraaf.IsPOVM`; $\otimes$ is the Kronecker product on $\mathbb C^{d_A\times d_B}$. Inputs and outputs are finite types (`Fin 4`, `Fin 2` in the main scenario: inputs $1,\dots,4$ become $0,\dots,3$). The Hilbert space of $\mathcal C_{qc}$ ranges over `Type`, which loses no Hilbert space up to unitary equivalence.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Eq. (1), p. 2; Sec. S1, Eq. (S1), p. 6; Sec. S4, p. 8; Corollaries S15, S16, p. 13

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM

open scoped ComplexOrder InnerProductSpace

namespace QBehNSA

/-!
# Behaviors and the three quantum models `C_q`, `C_qa`, `C_qc`

Gao, Ji, Liu, *Quantum Behaviors Are Not Semialgebraic*, arXiv:2609.18865v1, p. 1–2, Eq. (1);
Sec. S1, Eq. (S1), p. 6; Sec. S8 (Corollaries S15, S16), p. 13.

* A **behavior** with input sets `X` (Alice), `Y` (Bob) and outputs `Fin mA`, `Fin mB` is the
  real vector `p(a, b | i, j)`, coordinates `(a, b, i, j)`. The main scenario is
  `X = Y = Fin 4` (inputs `1, …, 4` ↦ `0, …, 3`) and two outputs `0, 1`: `ℝ⁶⁴`, with its
  Euclidean (= product) topology.
* `IsQRealization p dA dB` (Eq. (1)/(S1)): a density matrix `ρ` on `ℂ^dA ⊗ ℂ^dB` and POVMs
  `(E^a_i)_a` on `ℂ^dA`, `(G^b_j)_b` on `ℂ^dB` with `p(a,b|i,j) = Tr[ρ (E^a_i ⊗ G^b_j)]`.
  `ℂ^dA ⊗ ℂ^dB` is `ℂ^(Fin dA × Fin dB)` and `⊗` is the Kronecker product.
* `Cq X Y mA mB`: the union over all finite local dimensions (mixed states, POVMs).
* `Cqa X Y mA mB`: its Euclidean closure.
* `Cqc X Y` (binary outputs): a complex Hilbert space `H`, a unit vector `ψ`, orthogonal
  projections (selfadjoint idempotents) `A_i`, `B_j` with `A_i B_j = B_j A_i`, and
  `p(a,b|i,j) = ⟨ψ, A^a_i B^b_j ψ⟩`, `A^1_i = A_i`, `A^0_i = I − A_i` (likewise `B`); no
  same-party commutation, no separability or dimension bound. The Hilbert space ranges over
  `Type` (universe 0); every Hilbert space is isometric to one in `Type` (`ℓ²` of a cardinal),
  so this is an encoding. Inner products are conjugate-linear in the first argument.
* `CqcPVM X Y mA mB` (more than two outputs, Corollary S16): projection-valued measures
  `E^a_i`, `G^b_j` (orthogonal projections summing to `I` over the outcomes), commuting across
  parties, `p(a,b|i,j) = ⟨ψ, E^a_i G^b_j ψ⟩`. For two outputs it is the set `Cqc`.
* `Model`, `Cmodel t X Y` for `t ∈ {q, qa, qc}` in a binary scenario.
* `Synchronous p`: `p(1,0|i,i) = p(0,1|i,i) = 0` for every `i` (Sec. S4, p. 8), and the
  synchronous sector `Csync t n = C_t(n, n; 2, 2) ∩ {synchronous}` (Corollary S15, p. 13).
-/

/-- A behavior `p(a, b | i, j)`: inputs `i ∈ X`, `j ∈ Y`, outputs `a ∈ Fin mA`, `b ∈ Fin mB`;
the coordinate `(a, b, i, j)` holds `p(a, b | i, j)`. -/
abbrev Behavior (X Y : Type) (mA mB : ℕ) : Type := Fin mA × Fin mB × X × Y → ℝ

/-- A finite-dimensional tensor-product realization with local dimensions `dA`, `dB`
(arXiv:2609.18865v1, Eq. (1), p. 2; Eq. (S1), p. 6): a density matrix `ρ` on `ℂ^dA ⊗ ℂ^dB`,
POVMs `E i` on `ℂ^dA` and `G j` on `ℂ^dB`, and `p(a,b|i,j) = Tr[ρ (E^a_i ⊗ G^b_j)]`. -/
def IsQRealization {X Y : Type} {mA mB : ℕ} (p : Behavior X Y mA mB) (dA dB : ℕ) : Prop :=
  ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (E : X → Fin mA → Matrix (Fin dA) (Fin dA) ℂ) (G : Y → Fin mB → Matrix (Fin dB) (Fin dB) ℂ),
    WildeQIT.IsDensityOperator ρ ∧ (∀ i, FuchsVdGraaf.IsPOVM (E i)) ∧
    (∀ j, FuchsVdGraaf.IsPOVM (G j)) ∧
    ∀ a b i j, (p (a, b, i, j) : ℂ) = (ρ * Matrix.kroneckerMap (· * ·) (E i a) (G j b)).trace

/-- `C_q(X, Y; mA, mB)`: behaviors with a finite-dimensional tensor-product realization in some
finite local dimensions (arXiv:2609.18865v1, Eq. (1), p. 2; Eq. (S1), p. 6). -/
def Cq (X Y : Type) [Fintype X] [Fintype Y] (mA mB : ℕ) : Set (Behavior X Y mA mB) :=
  {p | ∃ dA dB : ℕ, IsQRealization p dA dB}

/-- `C_qa`: the Euclidean closure of `C_q` (arXiv:2609.18865v1, p. 2; Sec. S1, p. 6). -/
def Cqa (X Y : Type) [Fintype X] [Fintype Y] (mA mB : ℕ) : Set (Behavior X Y mA mB) :=
  closure (Cq X Y mA mB)

/-- The outcome operator of a binary projective measurement: `P^1 = P`, `P^0 = I − P`
(superscripts label outcomes, arXiv:2609.18865v1, p. 2 and p. 6). -/
noncomputable def outcomeOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) (a : Fin 2) : H →L[ℂ] H :=
  if a = 1 then P else 1 - P

/-- `C_qc(X, Y)` for binary outputs (arXiv:2609.18865v1, p. 2; Sec. S1, p. 6): behaviors
`p(a,b|i,j) = ⟨ψ, A^a_i B^b_j ψ⟩` with `ψ` a unit vector of a complex Hilbert space `H` and
orthogonal projections `A_i`, `B_j` satisfying `A_i B_j = B_j A_i` for all `i, j`. -/
def Cqc (X Y : Type) [Fintype X] [Fintype Y] : Set (Behavior X Y 2 2) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ψ : H) (A : X → H →L[ℂ] H) (B : Y → H →L[ℂ] H),
      ‖ψ‖ = 1 ∧ (∀ i, IsStarProjection (A i)) ∧ (∀ j, IsStarProjection (B j)) ∧
      (∀ i j, A i * B j = B j * A i) ∧
      ∀ a b i j, (p (a, b, i, j) : ℂ) = ⟪ψ, (outcomeOp (A i) a * outcomeOp (B j) b) ψ⟫_ℂ}

/-- The commuting-operator set with `mA`, `mB` outputs (arXiv:2609.18865v1, Corollary S16,
p. 13; read as the standard projection-valued model): projection-valued measures `E i`, `G j`
on a complex Hilbert space, commuting across parties, and `p(a,b|i,j) = ⟨ψ, E^a_i G^b_j ψ⟩`. -/
def CqcPVM (X Y : Type) [Fintype X] [Fintype Y] (mA mB : ℕ) : Set (Behavior X Y mA mB) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ψ : H) (E : X → Fin mA → H →L[ℂ] H) (G : Y → Fin mB → H →L[ℂ] H),
      ‖ψ‖ = 1 ∧ (∀ i a, IsStarProjection (E i a)) ∧ (∀ i, ∑ a, E i a = 1) ∧
      (∀ j b, IsStarProjection (G j b)) ∧ (∀ j, ∑ b, G j b = 1) ∧
      (∀ i a j b, E i a * G j b = G j b * E i a) ∧
      ∀ a b i j, (p (a, b, i, j) : ℂ) = ⟪ψ, (E i a * G j b) ψ⟫_ℂ}

/-- The three models `t ∈ {q, qa, qc}`. -/
inductive Model
  | q
  | qa
  | qc
  deriving DecidableEq

/-- `C_t(X, Y; 2, 2)` for `t ∈ {q, qa, qc}`. -/
def Cmodel (t : Model) (X Y : Type) [Fintype X] [Fintype Y] : Set (Behavior X Y 2 2) :=
  match t with
  | .q => Cq X Y 2 2
  | .qa => Cqa X Y 2 2
  | .qc => Cqc X Y

/-- A behavior with binary outputs is **synchronous** if `p(1,0|i,i) = p(0,1|i,i) = 0` for every
input `i` (arXiv:2609.18865v1, Sec. S4, p. 8). -/
def Synchronous {X : Type} (p : Behavior X X 2 2) : Prop :=
  ∀ i, p (1, 0, i, i) = 0 ∧ p (0, 1, i, i) = 0

/-- The synchronous binary sector `C^sync_t(n, 2) = C_t(n, n; 2, 2) ∩ {synchronous}`
(arXiv:2609.18865v1, Corollary S15, p. 13). -/
def Csync (t : Model) (n : ℕ) : Set (Behavior (Fin n) (Fin n) 2 2) :=
  Cmodel t (Fin n) (Fin n) ∩ {p | Synchronous p}

end QBehNSA


