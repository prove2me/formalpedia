-- Prove2me | Definitions.hex_fc.hex_66.Def_UncloneableBit_MoE
-- name    : UncloneableBit_MoE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:16.124621+00:00
-- url     : https://prove2.me/theorems/fc66d7d7-9f3f-5c24-b977-451d9624b3c4
-- title:
--   Monogamy-of-entanglement games, strategies, winning probability and the $d$-dimensional Haar-measure MoE game
-- statement:
--   - An **MoE game** $G=(\Theta,X,A,\mu,\{A^\theta_x\})$: questions $\Theta$ with distribution $\mu$, finite answers $X$, Alice's register $A$ and POVMs $\{A^\theta_x\}_x$.
--   - A **strategy** $(B,C,\{B^\theta_x\},\{C^\theta_x\},\rho_{ABC})$: finite registers, POVMs for Bob and Charlie for each question (measurable in $\theta$), and a state $\rho_{ABC}$ on $\mathbb C^A\otimes\mathbb C^B\otimes\mathbb C^C$.
--   - **Winning probability** $w(G,S)=\int\sum_x\operatorname{Tr}[(A^\theta_x\otimes B^\theta_x\otimes C^\theta_x)\rho_{ABC}]\,d\mu(\theta)$ (no factor $1/|X|$); quantum value $w(G)=\sup_Sw(G,S)$.
--   - The **$d$-dimensional Haar-measure MoE game**, $d=2k$: questions $U\in\mathcal U(\mathbb C^A)$, $A=\{0,1\}\times[k]$, Haar distributed, answers $\{0,1\}$, and $A^U_x=\overline U(|x\rangle\langle x|\otimes I)U^{\mathsf T}$.
--   - A strategy is **invariant under** $\pi_B,\pi_C$ when $B^U_x=\pi_B(U)B^I_x\pi_B(U)^\dagger$, $C^U_x=\pi_C(U)C^I_x\pi_C(U)^\dagger$, and **unitarily invariant** when this holds for continuous unitary representations.
--
--   **Formalization Note** The paper defines the Haar-measure game only in prose, as the dual of $Q_{\mathcal U(d),2}$. Alice's measurement $\overline U A_x U^{\mathsf T}$ is the one for which the Choi state $(\mathrm{id}\otimes\Phi)(\phi^+)$ of a cloning channel wins with probability $2\,\mathfrak c(Q,A)$ under the same measurements (the game sums over $x$, the attack averages), and for which an invariant $\rho_{ABC}$ intertwines $\overline U\otimes\pi_B(U)\otimes\pi_C(U)$, as the proof of Theorem 16 (p. 15) says. The other convention $U A_xU^\dagger$ gives the same Theorem 16, since $U\mapsto\overline U$ preserves the Haar measure and exchanges $m$ and $n$.
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Definition 7, pp. 25-26; Fig. 2 caption, p. 4; Theorem 16, p. 15

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

/-!
Monogamy-of-entanglement games, strategies and the winning probability
(Bhattacharyya–Broadbent–Culf, arXiv:2603.08916v2, Definition 7, pp. 25-26), and the
`d`-dimensional Haar-measure MoE game dual to `Q_{U(d),2}` (Fig. 2 caption, p. 4; Section 3.3,
p. 25; Theorem 16, p. 15).
-/

namespace UncloneableBit

/-- A monogamy-of-entanglement game `G = (Θ, X, A, µ, {A^θ_x})` (Definition 7, p. 25): questions
`Θ` with distribution `µ`, finite answers `X`, Alice's register `A`, and Alice's POVM `{A^θ_x}_x`
for question `θ`. The conditions are `MoEGame.IsValid`. -/
structure MoEGame (Θ X A : Type) [MeasurableSpace Θ] where
  /-- The question distribution `µ`. -/
  μ : Measure Θ
  /-- Alice's measurement `A^θ_x`. -/
  Am : Θ → X → Matrix A A ℂ

/-- The conditions of Definition 7: `µ` is a probability measure and each `{A^θ_x}_x` is a POVM
depending measurably on `θ`. -/
def MoEGame.IsValid {Θ X A : Type} [MeasurableSpace Θ] [Fintype X] [Fintype A] [DecidableEq A]
    (G : MoEGame Θ X A) : Prop :=
  IsProbabilityMeasure G.μ ∧ (∀ θ, IsPOVM (G.Am θ)) ∧ ∀ x i j, Measurable fun θ => G.Am θ x i j

/-- A strategy `S = (B, C, {B^θ_x}, {C^θ_x}, ρ_ABC)` for the MoE game `G` (Definition 7, p. 26):
POVMs for Bob and Charlie for each question (measurable in the question) and a shared state
`ρ_ABC` on `H_A ⊗ H_B ⊗ H_C`. -/
structure MoEStrategy {Θ X A : Type} [MeasurableSpace Θ] [Fintype X] [Fintype A]
    (G : MoEGame Θ X A) (B C : Type) [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] where
  /-- Bob's measurement `B^θ_x`. -/
  Bm : Θ → X → Matrix B B ℂ
  /-- Charlie's measurement `C^θ_x`. -/
  Cm : Θ → X → Matrix C C ℂ
  /-- The shared state `ρ_ABC`. -/
  ρ : Matrix (A × B × C) (A × B × C) ℂ
  povmB : ∀ θ, IsPOVM (Bm θ)
  povmC : ∀ θ, IsPOVM (Cm θ)
  measB : ∀ x i j, Measurable fun θ => Bm θ x i j
  measC : ∀ x i j, Measurable fun θ => Cm θ x i j
  state : IsDensity ρ

/-- The winning probability (Eq. (4), p. 26)
`w(G, S) = ∫ ∑_x Tr[(A^θ_x ⊗ B^θ_x ⊗ C^θ_x) ρ_ABC] dµ(θ)` (no `1/|X|` factor). -/
noncomputable def winProb {Θ X A : Type} [MeasurableSpace Θ] [Fintype X] [Fintype A]
    {G : MoEGame Θ X A} {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (S : MoEStrategy G B C) : ℝ :=
  ∫ θ, ∑ x, (((G.Am θ x ⊗ₖ (S.Bm θ x ⊗ₖ S.Cm θ x)) * S.ρ).trace).re ∂G.μ

/-- The quantum value `w(G) = sup_S w(G, S)` (p. 26) over strategies of every finite dimension. -/
noncomputable def quantumValue {Θ X A : Type} [MeasurableSpace Θ] [Fintype X] [Fintype A]
    (G : MoEGame Θ X A) : ℝ :=
  sSup {p : ℝ | ∃ (b c : ℕ) (S : MoEStrategy G (Fin b) (Fin c)), winProb S = p}

/-- The `d`-dimensional Haar-measure MoE game, `d = 2k` (the dual of `Q_{U(d),2}`, Fig. 2, p. 4,
and Section 3.3, p. 25): questions `U ∈ U(H_A)`, `H_A = ℂ^{{0,1} × [k]}`, Haar distributed,
answers `{0,1}`, and Alice's projector `A^U_x = Ū (|x⟩⟨x| ⊗ I) Uᵀ = conj(U A_x U†)` (the
measurement that makes `w(G, S) = c(Q_{U(d),2}, A)` for the Choi state `ρ_ABC = (id ⊗ Φ)(ϕ⁺)`, and
for which `ρ_ABC` intertwines `Ū ⊗ π_B(U) ⊗ π_C(U)`, p. 15). -/
noncomputable def haarGame (k : ℕ) :
    MoEGame (Matrix.unitaryGroup (Fin 2 × Fin k) ℂ) (Fin 2) (Fin 2 × Fin k) where
  μ := haarU (Fin 2 × Fin k)
  Am := fun U x => (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ).map star * Abit k x *
    (U : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)ᵀ

section Invariance

variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
  {G : MoEGame (Matrix.unitaryGroup A ℂ) X A}
  {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The strategy's measurements are covariant under `π_B`, `π_C`:
`B^U_x = π_B(U) B^I_x π_B(U)†`, `C^U_x = π_C(U) C^I_x π_C(U)†`. -/
def MoEStrategy.IsInvariantWith (S : MoEStrategy G B C)
    (πB : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (πC : Matrix.unitaryGroup A ℂ → Matrix C C ℂ) :
    Prop :=
  ∀ U x, S.Bm U x = πB U * S.Bm 1 x * star (πB U) ∧ S.Cm U x = πC U * S.Cm 1 x * star (πC U)

/-- A unitarily invariant strategy: covariant under some continuous unitary representations
`π_B`, `π_C` of `U(d)` (the strategy analogue of Definition 2, p. 6, used in Theorem 16). -/
def MoEStrategy.IsUnitarilyInvariant (S : MoEStrategy G B C) : Prop :=
  ∃ (πB : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (πC : Matrix.unitaryGroup A ℂ → Matrix C C ℂ),
    IsUnitaryRep πB ∧ IsUnitaryRep πC ∧ S.IsInvariantWith πB πC

end Invariance

end UncloneableBit


