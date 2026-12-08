-- Prove2me | Definitions.hex_2b.hex_9f.Def_QReadingCap_CellClasses
-- name    : QReadingCap_CellClasses
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:45.604531+00:00
-- url     : https://prove2.me/theorems/2b9f7403-478d-56a7-96cf-684fe42f333a
-- title:
--   Environment-parametrized, jointly teleportation-simulable and jointly covariant memory cells; LOCC channels; covariance and $\mathcal N^{\mathrm{cov}}_G$
-- statement:
--   Finite-dimensional systems, except `IsEnvParamSep`.
--
--   - **Environment-parametrized** (Definition 3): the $\theta^x_E$ are states and one channel $F_{B'E\to B}$ satisfies $N^x(\rho)=F(\rho\otimes\theta^x)$ for all states $\rho$ and all $x$. `IsEnvParamSep` is the same definition on systems of arbitrary (separable) dimension, with $F$ given by a countable Kraus family (used for Theorem 1).
--   - **LOCC channel** (Section II-C): the published `WildeQIT.EntManip.IsLOCC`, a finite nonempty composition of rounds $\sum_yE^y_A\otimes F^y_B$ (II.22) and $\sum_yE^y_B\otimes F^y_A$ (II.23) between finite-dimensional systems. `IsLOCCToBob`: such a channel followed by discarding Alice's systems, so that the output is Bob's $B$.
--   - **Jointly teleportation-simulable** (Definition 4): the $\omega^x_{RB}$ are states and one LOCC channel $L$ for the cut $RB'|B$ satisfies $N^x(\rho)=L(\rho_{B'}\otimes\omega^x_{RB})$ for all states $\rho$, $x$.
--   - **Projective unitary representation**: unitaries with $U(g)U(h)=c(g,h)U(gh)$, $|c|=1$. **Covariance** (II.24): $N(U(g)\rho U(g)^\dagger)=V(g)N(\rho)V(g)^\dagger$. **One-design** (Definition 1): $\frac1{|G|}\sum_gU(g)\rho U(g)^\dagger=I/d$ for all states.
--   - **Jointly covariant** (Definition 5): one finite group $G$, one one-design $U$ on $B'$ and one $V$ on $B$ for which every $N^x$ is covariant.
--   - $\mathcal N^{\mathrm{cov}}_G=\{\mathcal N\circ\mathcal U^g\}_{g\in G}$ (Definition 11); the **Choi state** $(\mathrm{id}_R\otimes N)(\Phi_{RB'})$ (II.1).
--
--   **Formalization Note** Covariance is with respect to projective representations (Section II-D says "projective unitary representations"); the Heisenberg–Weyl operators are one. Joint covariance uses one pair $(U,V)$ for all $x$, which the proof of Proposition 1 uses (one POVM $\{E^g\}$, one set of corrections).
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Section II-C (p. 4, (II.22)–(II.23)), Section II-D (p. 4, (II.24), Definition 1), Section III (pp. 4–5, Definitions 3–5) and Definition 11 (p. 11)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3,
Section II-C (p. 4, LOCC, (II.22)–(II.23)), Section II-D (p. 4, covariance (II.24) and
Definition 1), Section III (pp. 4–5, Definitions 3–5) and Definition 11 (p. 11): classes of
finite-dimensional memory cells.

* `IsEnvParam N θ` (Definition 3): there is one interaction channel `F_{B'E→B}` with
  `N^x(ρ) = F(ρ ⊗ θ^x)` for all states `ρ` and all `x`; the `θ^x` are states of `E`.
* `IsEnvParamSep N θ`: the same on systems of arbitrary dimension, `F` a countable Kraus family
  (used for Theorem 1, which the paper applies to the bosonic thermal cell in (VI.60)).
* LOCC channels (Section II-C) are the published `WildeQIT.EntManip.IsLOCC`: finite nonempty
  compositions of one-way rounds `∑_y E^y_A ⊗ F^y_B` (Alice's instrument `{E^y}`, Bob's channels
  `F^y`) and `∑_y E^y_B ⊗ F^y_A`, finite-dimensional systems that may change between rounds.
* `IsLOCCToBob L`: an LOCC channel for the cut `RB'|B` followed by discarding Alice's systems; the
  output is Bob's system `B`.
* `IsJTS N ω` (Definition 4): jointly teleportation-simulable with resource states `ω^x_{RB}`:
  `N^x(ρ) = L(ρ_{B'} ⊗ ω^x_{RB})` for one LOCC channel `L` (Alice: `R B'`, Bob: `B`).
* `IsProjUnitaryRep U`: `g ↦ U(g)` unitary with `U(g)U(h) = c(g,h) U(gh)`, `|c(g,h)| = 1`.
* `IsCovariant N U V` (II.24); `IsOneDesign U` (Definition 1:
  `(1/|G|) ∑_g U(g) ρ U(g)† = I/d` for every state `ρ`).
* `IsJointlyCovariant N` (Definition 5): one finite group `G`, one one-design projective unitary
  representation `U` on `B'` and one projective unitary representation `V` on `B` with respect
  to which every `N^x` is covariant.
* `ncovCell N U` (Definition 11): `N^cov_G = {N ∘ U^g}_{g ∈ G}`, `U^g(·) = U(g)(·)U(g)†`.
* `choiState N = (id_R ⊗ N)(Φ_{RB'})`, Eq. (II.1).
-/

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QReadingCap

attribute [local instance] Classical.propDecidable

/-- Environment-parametrized memory cell with environment states `{θ^x}` (Definition 3): the
`θ^x` are states and there is one interaction channel `F_{B'E→B}` (finite Kraus form) with
`N^x(ρ) = F(ρ ⊗ θ^x)` for every input state `ρ` and every `x`. -/
def IsEnvParam {χ β' β ε : Type} [Fintype β'] [DecidableEq β'] [Fintype β] [Fintype ε]
    [DecidableEq ε] (N : Cell χ β' β) (θ : χ → Matrix ε ε ℂ) : Prop :=
  (∀ x, IsState (θ x)) ∧
    ∃ F : WildeQIT.QChannel (β' × ε) β,
      ∀ ρ : Matrix β' β' ℂ, IsState ρ → ∀ x, N x ρ = F.apply (ρ ⊗ₖ θ x)

/-- Environment-parametrized memory cell (Definition 3) on systems of arbitrary dimension (the
Hilbert spaces of Section II-A are not restricted): the `θ^x` are states of `E` and there is one
quantum channel `F_{B'E→B}` (a countable Kraus family, `IsKrausChannel`) with
`N^x(ρ) = F(ρ ⊗ θ^x)` for every input state `ρ` and every `x`. -/
def IsEnvParamSep {χ β' β ε : Type} (N : Cell χ β' β) (θ : χ → Matrix ε ε ℂ) : Prop :=
  (∀ x, IsState (θ x)) ∧
    ∃ F : Matrix (β' × ε) (β' × ε) ℂ → Matrix β β ℂ, IsKrausChannel F ∧
      ∀ ρ : Matrix β' β' ℂ, IsState ρ → ∀ x, N x ρ = F (tensor2 ρ (θ x))

/-- An LOCC channel `L_{AB→B}` for the cut `A|B` whose output is Bob's system `B`: an LOCC channel
`Φ` (published `WildeQIT.EntManip.IsLOCC`: a finite nonempty composition of the one-way rounds
(II.22)–(II.23), finite-dimensional systems) followed by discarding Alice's final system. -/
def IsLOCCToBob {α β₀ β : Type} [Fintype α] [DecidableEq α] [Fintype β₀] [DecidableEq β₀]
    (L : Matrix (α × β₀) (α × β₀) ℂ → Matrix β β ℂ) : Prop :=
  ∃ (α' : Type) (_ : Fintype α') (Φ : Matrix (α × β₀) (α × β₀) ℂ → Matrix (α' × β) (α' × β) ℂ),
    WildeQIT.EntManip.IsLOCC Φ ∧ ∀ X, L X = trL (Φ X)

/-- The input `ρ_{B'} ⊗ ω_{RB}` of a teleportation simulation, arranged for the cut `RB'|B`:
Alice holds `R B'` (left factor, `R` first), Bob holds `B`. -/
def jtsInput {ρR β' β : Type} (ρ : Matrix β' β' ℂ) (ω : Matrix (ρR × β) (ρR × β) ℂ) :
    Matrix ((ρR × β') × β) ((ρR × β') × β) ℂ :=
  fun p q => ρ p.1.2 q.1.2 * ω (p.1.1, p.2) (q.1.1, q.2)

/-- Jointly teleportation-simulable memory cell with resource states `{ω^x_{RB}}` (Definition 4):
there is one LOCC channel `L_{B'RB→B}` (cut `RB'|B`) with `N^x(ρ) = L(ρ ⊗ ω^x)` for every input state
`ρ` and every `x`; the `ω^x` are states. -/
def IsJTS {χ ρR β' β : Type} [Fintype ρR] [DecidableEq ρR] [Fintype β'] [DecidableEq β']
    [Fintype β] [DecidableEq β] (N : Cell χ β' β) (ω : χ → Matrix (ρR × β) (ρR × β) ℂ) : Prop :=
  (∀ x, IsState (ω x)) ∧
    ∃ L : Matrix ((ρR × β') × β) ((ρR × β') × β) ℂ → Matrix β β ℂ, IsLOCCToBob L ∧
      ∀ ρ : Matrix β' β' ℂ, IsState ρ → ∀ x, N x ρ = L (jtsInput ρ (ω x))

/-- A projective unitary representation `g ↦ U(g)` of a group: unitaries with
`U(g) U(h) = c(g,h) U(gh)` for scalars `|c(g,h)| = 1` (Section II-D; a unitary representation is
the case `c = 1`). -/
def IsProjUnitaryRep {G α : Type} [Group G] [Fintype α] [DecidableEq α] (U : G → Matrix α α ℂ) :
    Prop :=
  (∀ g, U g ∈ Matrix.unitaryGroup α ℂ) ∧
    ∃ c : G → G → ℂ, (∀ g h, ‖c g h‖ = 1) ∧ ∀ g h, U g * U h = c g h • U (g * h)

/-- Covariance (II.24): `N(U(g) ρ U(g)†) = V(g) N(ρ) V(g)†` for every state `ρ` and every `g`. -/
def IsCovariant {G β' β : Type} [Fintype β'] [Fintype β] (N : Matrix β' β' ℂ → Matrix β β ℂ) (U : G → Matrix β' β' ℂ)
    (V : G → Matrix β β ℂ) : Prop :=
  ∀ ρ : Matrix β' β' ℂ, IsState ρ → ∀ g, N (U g * ρ * (U g)ᴴ) = V g * N ρ * (V g)ᴴ

/-- Unitary one-design (Definition 1): `(1/|G|) ∑_g U(g) ρ U(g)†` is the maximally mixed state
`I/d` for every state `ρ` (`d = |B'|`). -/
def IsOneDesign {G β' : Type} [Fintype G] [Fintype β'] [DecidableEq β']
    (U : G → Matrix β' β' ℂ) : Prop :=
  ∀ ρ : Matrix β' β' ℂ, IsState ρ →
    ((Fintype.card G : ℂ))⁻¹ • ∑ g, U g * ρ * (U g)ᴴ = ((Fintype.card β' : ℂ))⁻¹ • 1

/-- Jointly covariant memory cell (Definition 5 with Definition 1): there are a finite group `G`,
a projective unitary representation `U` on `B'` that is a one-design and a projective unitary
representation `V` on `B` such that every `N^x` is covariant with respect to `(U, V)`. -/
def IsJointlyCovariant {χ β' β : Type} [Fintype β'] [DecidableEq β'] [Fintype β] [DecidableEq β]
    (N : Cell χ β' β) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (U : G → Matrix β' β' ℂ) (V : G → Matrix β β ℂ),
    IsProjUnitaryRep U ∧ IsProjUnitaryRep V ∧ IsOneDesign U ∧ ∀ x, IsCovariant (N x) U V

/-- The memory cell `N^cov_G = {N ∘ U^g}_{g ∈ G}` of Definition 11, `U^g(·) = U(g)(·)U(g)†`. -/
def ncovCell {G β' β : Type} [Fintype β'] (N : Matrix β' β' ℂ → Matrix β β ℂ) (U : G → Matrix β' β' ℂ) :
    Cell G β' β :=
  fun g X => N (U g * X * (U g)ᴴ)

/-- The Choi state `(id_R ⊗ N)(Φ_{RB'})` of a map `N`, `R ≅ B'`, Eq. (II.1). -/
def choiState {β' β : Type} [Fintype β'] (N : Matrix β' β' ℂ → Matrix β β ℂ) :
    Matrix (β' × β) (β' × β) ℂ :=
  ampl N (maxEnt β')

end QReadingCap


