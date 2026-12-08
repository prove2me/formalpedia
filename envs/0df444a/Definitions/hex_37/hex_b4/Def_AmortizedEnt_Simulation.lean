-- Prove2me | Definitions.hex_37.hex_b4.Def_AmortizedEnt_Simulation
-- name    : AmortizedEnt_Simulation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:11.561484+00:00
-- url     : https://prove2.me/theorems/37b48934-d38c-5efd-8356-a9ab1cc7b6c5
-- title:
--   Teleportation-simulable and PPT-simulable channels, exact and $(\varepsilon,\omega)$-approximate
-- statement:
--   A channel $\mathcal N_{A\to B}$ is **teleportation-simulable** with resource state $\omega_{RB}$ (Eq. (2.32)) if $\mathcal N_{A\to B}(\rho_A)=\mathcal L_{ARB\to B}(\rho_A\otimes\omega_{RB})$ for all input states $\rho_A$, with $\mathcal L$ an LOCC channel between the sender (systems $A,R$) and the receiver (system $B$ of the resource). A **PPT channel** from $A:B$ to $A':B'$ is a channel $\mathcal P$ with $T_{B'}\circ\mathcal P\circ T_B$ completely positive and trace preserving (Section 4.1). $\mathcal N$ is **$\omega$-PPT-simulable** (Definition 16) if $\mathcal N(\rho_A)=\mathcal P_{ARB\to B}(\rho_A\otimes\omega_{RB})$ with $\mathcal P$ a PPT channel for the cut $AR|B$. $\mathcal N$ is **$(\varepsilon,\omega_{RB})$-approximately teleportation- (PPT-) simulable** (Definition 19) if some exactly teleportation- (PPT-) simulable $\mathcal M$ with the same resource has $\tfrac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$.
--
--   **Formalization Note** The receiver's share of the resource is a separate finite system `Bres` (the paper also writes it $B$, like the channel output). The simulating channel has trivial (`Unit`) output on the sender's side. The paper's PPT-channel sentence writes "$T_{B'}\circ\mathcal N_{AB\to A'B'}\circ T_B$" for the channel it calls $\mathcal P$; the definition uses $\mathcal P$.
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, pp. 8–9 (Eq. (2.32)), pp. 18–19 (Section 4.1, Definition 16), p. 21 (Definition 19)

import Mathlib
import Definitions.hex_79.hex_71.Def_AmortizedEnt_Basic
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC

open Matrix
open scoped Kronecker

noncomputable section

namespace AmortizedEnt

/-!
# Teleportation-simulable and PPT-simulable channels, exact and approximate

Kaur–Wilde, arXiv:1707.07721v3, Eq. (2.32) (p. 8), Section 4.1 (pp. 18–19), Definition 16 (p. 19),
Definition 19 (p. 21).
-/

/-- **Teleportation-simulable channel** (Eq. (2.32), pp. 8–9): `N_{A→B}` is teleportation-simulable
with associated resource state `ω_{RB}` (`R` held by the sender, `B` — here `Bres`, any finite
system — by the receiver) if for every input state `ρ_A`,
`N_{A→B}(ρ_A) = L_{ARB→B}(ρ_A ⊗ ω_{RB})`, where `L` is an LOCC channel between the sender
(systems `A`, `R`) and the receiver (system `Bres`): published `WildeQIT.EntManip.IsLOCC` across
`(A × R) : Bres`, with trivial (`Unit`) output on the sender's side and the channel output `B` on
the receiver's side. -/
def IsTeleSimulable {A B R Bres : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype R] [DecidableEq R] [Fintype Bres] [DecidableEq Bres]
    (N : WildeQIT.QChannel A B) (ω : Matrix (R × Bres) (R × Bres) ℂ) : Prop :=
  WildeQIT.IsDensityOperator ω ∧
  ∃ L : Matrix ((A × R) × Bres) ((A × R) × Bres) ℂ → Matrix (Unit × B) (Unit × B) ℂ,
    WildeQIT.EntManip.IsLOCC L ∧
    ∀ ρ : Matrix A A ℂ, WildeQIT.IsDensityOperator ρ →
      N.apply ρ = Matrix.reindex (Equiv.punitProd B) (Equiv.punitProd B) (L (assocL (ρ ⊗ₖ ω)))

/-- **PPT (positive-partial-transpose preserving) channel** from `A:B` to `A':B'` (Section 4.1,
p. 18, [Rai01]): a quantum channel `P` such that `T_{B'} ∘ P ∘ T_B` is completely positive and
trace preserving, `T` the partial transpose of the second (receiver's) factor. -/
def IsPPTChannel {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b']
    (P : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ) : Prop :=
  IsCPTPMap P ∧ IsCPTPMap (fun X => partialTransposeRight (P (partialTransposeRight X)))

/-- **ω-PPT-simulable channel** (Definition 16, p. 19): `N_{A→B}(ρ_A) = P_{ARB→B}(ρ_A ⊗ ω_{RB})`
for every input state `ρ_A`, with `P` a PPT channel with respect to the cut `AR | B` at the input
(`Bres` the receiver's share of the resource; trivial sender output). -/
def IsPPTSimulable {A B R Bres : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype R] [DecidableEq R] [Fintype Bres] [DecidableEq Bres]
    (N : WildeQIT.QChannel A B) (ω : Matrix (R × Bres) (R × Bres) ℂ) : Prop :=
  WildeQIT.IsDensityOperator ω ∧
  ∃ P : Matrix ((A × R) × Bres) ((A × R) × Bres) ℂ → Matrix (Unit × B) (Unit × B) ℂ,
    IsPPTChannel P ∧
    ∀ ρ : Matrix A A ℂ, WildeQIT.IsDensityOperator ρ →
      N.apply ρ = Matrix.reindex (Equiv.punitProd B) (Equiv.punitProd B) (P (assocL (ρ ⊗ₖ ω)))

/-- **(ε, ω_{RB})-approximately teleportation-simulable** (Definition 19, Eq. (5.1), p. 21): there
is a channel `M_{A→B}` that is exactly teleportation-simulable with associated resource state
`ω_{RB}` such that `½‖N − M‖_⋄ ≤ ε` (half the diamond norm). -/
def IsApproxTeleSimulable {A B R Bres : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype Bres] [DecidableEq Bres]
    (N : WildeQIT.QChannel A B) (ω : Matrix (R × Bres) (R × Bres) ℂ) (ε : ℝ) : Prop :=
  ∃ M : WildeQIT.QChannel A B, IsTeleSimulable M ω ∧ halfDiamondDist N M ≤ ε

/-- **(ε, ω_{RB})-approximately PPT-simulable** (Definition 19, p. 21): some exactly
ω-PPT-simulable channel `M` has `½‖N − M‖_⋄ ≤ ε`. -/
def IsApproxPPTSimulable {A B R Bres : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype Bres] [DecidableEq Bres]
    (N : WildeQIT.QChannel A B) (ω : Matrix (R × Bres) (R × Bres) ℂ) (ε : ℝ) : Prop :=
  ∃ M : WildeQIT.QChannel A B, IsPPTSimulable M ω ∧ halfDiamondDist N M ≤ ε

end AmortizedEnt


