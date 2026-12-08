-- Prove2me | Definitions.hex_b6.hex_57.Def_AmortizedEnt_ResourceTheory
-- name    : AmortizedEnt_ResourceTheory
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:11.964263+00:00
-- url     : https://prove2.me/theorems/b657126b-3da9-583b-a3bd-7b52cd650975
-- title:
--   General resource theories: free states and channels, resourcefulness measures, $V_A(\mathcal N)$, protocols, $\nu$-freely-simulable channels
-- statement:
--   A **resource theory** (Section 7) has a set of free states on every system and a set of free channels, such that a free state remains free after a free channel acts on it. A **resourcefulness measure** $V$ is (1) monotone non-increasing under free channels and (2) zero on free states. The **amortized resourcefulness** of a channel is $V_A(\mathcal N)=\sup_{\rho_{RA}}V((\mathrm{id}_R\otimes\mathcal N)(\rho_{RA}))-V(\rho_{RA})$ (7.1). A **protocol** accesses $\mathcal N$ $n\ge1$ times with a free channel before the first use ($\mathcal F_1$, no input), between uses and after the last one (Figure 4). $\mathcal N$ is **$\nu$-freely-simulable** (Definition 22) if there exist a resourceful state $\nu$ and a free channel $\mathcal F$ with $\mathcal N(\rho)=\mathcal F(\rho\otimes\nu)$ for all input states $\rho$.
--
--   **Formalization Note** Free states are states and free channels are quantum channels. $V$ takes values in the extended reals (the paper's example $\inf_{\sigma\in\mathcal F}D(\rho\|\sigma)$ can be $+\infty$); no finiteness is assumed. "Resourceful" is read as "not free".
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, pp. 24–25 (Section 7, Eq. (7.1), Definition 22, Figures 4–5)

import Mathlib
import Definitions.hex_79.hex_71.Def_AmortizedEnt_Basic

open Matrix
open scoped Kronecker

noncomputable section

namespace AmortizedEnt

/-!
# General resource theories (Section 7)

Kaur–Wilde, arXiv:1707.07721v3, Section 7, pp. 24–25, Eq. (7.1), Definition 22, Figures 4–5.
-/

/-- **A resource theory** (p. 24): a set of free quantum states on every finite system and a set
of free channels, with the property that a free state remains free after a free channel acts on
it. Free states are states and free channels are quantum channels. -/
structure ResourceTheory where
  /-- The free states `F` on each finite system. -/
  IsFree : ∀ {a : Type} [Fintype a] [DecidableEq a], Matrix a a ℂ → Prop
  /-- The free channels between finite systems. -/
  IsFreeChannel : ∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b],
    (Matrix a a ℂ → Matrix b b ℂ) → Prop
  free_isState : ∀ {a : Type} [Fintype a] [DecidableEq a] (ρ : Matrix a a ℂ),
    IsFree ρ → WildeQIT.IsDensityOperator ρ
  freeChannel_isCPTP : ∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (F : Matrix a a ℂ → Matrix b b ℂ), IsFreeChannel F → IsCPTPMap F
  freeChannel_preserves : ∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (F : Matrix a a ℂ → Matrix b b ℂ) (ρ : Matrix a a ℂ), IsFreeChannel F → IsFree ρ →
    IsFree (F ρ)

/-- A function of quantum states on every finite system, valued in `EReal`. -/
structure StateFun where
  /-- `V(ρ)` for an operator `ρ` on a finite system. -/
  val : ∀ {a : Type} [Fintype a] [DecidableEq a], Matrix a a ℂ → EReal

/-- **Resourcefulness measure** of a resource theory (p. 24): `V` is (1) monotone non-increasing
under the action of a free channel on states and (2) equal to zero on free states. -/
def IsResourceMeasure (T : ResourceTheory) (V : StateFun) : Prop :=
  (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (F : Matrix a a ℂ → Matrix b b ℂ) (ρ : Matrix a a ℂ),
      T.IsFreeChannel F → WildeQIT.IsDensityOperator ρ → V.val (F ρ) ≤ V.val ρ) ∧
  (∀ {a : Type} [Fintype a] [DecidableEq a] (ρ : Matrix a a ℂ), T.IsFree ρ → V.val ρ = 0)

/-- **Amortized resourcefulness** (Eq. (7.1), p. 24):
`V_A(N) = sup_{ρ_{RA}} V((id_R ⊗ N_{A→B})(ρ_{RA})) − V(ρ_{RA})`, over every finite reference
dimension and every state `ρ_{RA}`. -/
def amortizedResource (V : StateFun) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (N : WildeQIT.QChannel A B) : EReal :=
  ⨆ (r : ℕ) (ρ : {ρ : Matrix (Fin r × A) (Fin r × A) ℂ // WildeQIT.IsDensityOperator ρ}),
    V.val (applyRight N ρ.1) - V.val ρ.1

/-- **A protocol accessing `N` a total of `n ≥ 1` times with free channels in between**
(Section 7, p. 24, Figure 4): `F₁` (input: the trivial system) prepares `ρ_{R_1A_1}`;
`σ_{R_iB_i} = (id_{R_i} ⊗ N)(ρ_{R_iA_i})`; `F_{i+1}` maps `σ_{R_iB_i}` to `ρ_{R_{i+1}A_{i+1}}`;
`F_{n+1}` maps `σ_{R_nB_n}` to the final state `ω` on a system `Ω`. Reference dimensions
`R_i = Fin (r i)` are arbitrary. All channels are free (the `n − 1` intermediate ones, the first and
the last). -/
structure ResourceProtocol (T : ResourceTheory) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (N : WildeQIT.QChannel A B) (n : ℕ) (Ω : Type) [Fintype Ω]
    [DecidableEq Ω] where
  /-- Dimension of the reference system `R_i` (0-based). -/
  r : ℕ → ℕ
  /-- The first free channel `F₁` (no input). -/
  first : Matrix Unit Unit ℂ → Matrix (Fin (r 0) × A) (Fin (r 0) × A) ℂ
  /-- The free channel after channel use `i` (0-based). -/
  step : (i : ℕ) → Matrix (Fin (r i) × B) (Fin (r i) × B) ℂ →
    Matrix (Fin (r (i + 1)) × A) (Fin (r (i + 1)) × A) ℂ
  /-- The last free channel `F_{n+1}`. -/
  last : Matrix (Fin (r (n - 1)) × B) (Fin (r (n - 1)) × B) ℂ → Matrix Ω Ω ℂ
  first_free : T.IsFreeChannel first
  step_free : ∀ i, i + 1 < n → T.IsFreeChannel (step i)
  last_free : T.IsFreeChannel last

namespace ResourceProtocol

variable {T : ResourceTheory} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] {N : WildeQIT.QChannel A B} {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The state `ρ_{R_iA_i}` before channel use `i` (0-based). -/
def before (P : ResourceProtocol T N n Ω) :
    (i : ℕ) → Matrix (Fin (P.r i) × A) (Fin (P.r i) × A) ℂ
  | 0 => P.first 1
  | i + 1 => P.step i (applyRight N (before P i))

/-- The final state `ω = F_{n+1}(σ_{R_nB_n})`. -/
def finalState (P : ResourceProtocol T N n Ω) : Matrix Ω Ω ℂ :=
  P.last (applyRight N (P.before (n - 1)))

end ResourceProtocol

/-- **ν-freely-simulable channel** (Definition 22, p. 25): there exist a resourceful (not free)
state `ν` (here given) and a free channel `F` such that `N(ρ) = F(ρ ⊗ ν)` for all input states
`ρ`. -/
def IsFreelySimulable (T : ResourceTheory) {A B C : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (N : WildeQIT.QChannel A B)
    (ν : Matrix C C ℂ) : Prop :=
  WildeQIT.IsDensityOperator ν ∧ ¬ T.IsFree ν ∧
  ∃ F : Matrix (A × C) (A × C) ℂ → Matrix B B ℂ, T.IsFreeChannel F ∧
    ∀ ρ : Matrix A A ℂ, WildeQIT.IsDensityOperator ρ → N.apply ρ = F (ρ ⊗ₖ ν)

end AmortizedEnt


