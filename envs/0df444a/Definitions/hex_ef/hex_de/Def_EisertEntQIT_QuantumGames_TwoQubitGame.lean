-- Prove2me | Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame
-- name    : EisertEntQIT_QuantumGames_TwoQubitGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:07:00.385242+00:00
-- url     : https://prove2.me/theorems/efde243d-9513-5e17-b54d-faef736e8475
-- title:
--   Section 6.4, Eqs. (6.8)-(6.61), Fig. 6.8 — the two-qubit quantum game: state, measurement, pay-offs, Prisoners' Dilemma and Chicken tables, $S^{(6.1)}$-$S^{(6.3)}$, $Q$, $M$, mixed strategies, $R$
-- statement:
--   The two-qubit quantum binary-choice game on $\mathcal H=\mathbb C^2\otimes\mathbb C^2$ (basis $|xy\rangle$, Alice's qubit first).
--
--   * Classical strategies $C\simeq\mathbb 1$, $D\simeq\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ (6.18); outcome labels $0=C$, $1=D$.
--   * Initial vector $|\psi_{CC}\rangle=(|00\rangle+i|11\rangle)/\sqrt2$ (6.11), $\rho=|\psi_{CC}\rangle\langle\psi_{CC}|$.
--   * Pure strategies are $2\times2$ matrices $U_A,U_B$ ($\mathcal E\simeq U$); the final state is $\sigma=(U_A\otimes U_B)\rho(U_A\otimes U_B)^\dagger$ (6.9).
--   * For an initial vector $\psi_0$, the arbiter measures $\pi_{xy}=|\psi_{xy}\rangle\langle\psi_{xy}|$ with $|\psi_{xy}\rangle=(X_x\otimes X_y)|\psi_0\rangle$, $X_C=C$, $X_D=D$ ((6.56)-(6.59); for $\psi_0=\psi_{CC}$ these are (6.12)-(6.15) up to a sign). The expected pay-off for a table $T$ is $\sum_{x,y}T_{xy}\,\mathrm{tr}[\pi_{xy}\sigma]$ (6.16)-(6.17).
--   * Prisoners' Dilemma (6.20)-(6.21): $A_{CC}=B_{CC}=3$, $A_{DD}=B_{DD}=1$, $A_{CD}=B_{DC}=0$, $A_{DC}=B_{CD}=5$. Chicken (Fig. 6.8): $A_{CC}=B_{CC}=6$, $A_{CD}=B_{DC}=2$, $A_{DC}=B_{CD}=8$, $A_{DD}=B_{DD}=0$. $P_A,P_B$ denote the pay-offs with initial state $\psi_{CC}$.
--   * $U(\theta)=\begin{pmatrix}\cos\frac\theta2&\sin\frac\theta2\\-\sin\frac\theta2&\cos\frac\theta2\end{pmatrix}$ (6.22), $U(\theta,\phi)=\begin{pmatrix}e^{i\phi}\cos\frac\theta2&\sin\frac\theta2\\-\sin\frac\theta2&e^{-i\phi}\cos\frac\theta2\end{pmatrix}$ (6.27); $S^{(6.1)}=\{U(\theta):\theta\in[0,\pi]\}$, $S^{(6.2)}=\{U(\theta,\phi):\theta\in[0,\pi],\phi\in[0,\pi/2]\}$, $S^{(6.3)}$ = all unitary $2\times2$ matrices.
--   * $Q=\begin{pmatrix}i&0\\0&-i\end{pmatrix}$ (6.31), $M=\frac1{\sqrt2}\begin{pmatrix}i&1\\-1&-i\end{pmatrix}$ (6.54).
--   * Mixed strategies $\mu=(p_i,U_i)$, $\nu=(q_j,V_j)$: final state $\sigma=\sum_{i,j}p_iq_j(U_i\otimes V_j)\rho(U_i\otimes V_j)^\dagger$ (6.38) and its expected pay-off. $\mu$ **realizes $R$** ($\rho\mapsto\mathbb 1/4$, (6.48)) if $\sum_ip_i(U_i\otimes\mathbb 1)\rho(U_i\otimes\mathbb 1)^\dagger=\mathbb 1/4$ (6.49); for Bob, $\sum_jq_j(\mathbb 1\otimes V_j)\rho(\mathbb 1\otimes V_j)^\dagger=\mathbb 1/4$.
--   * Against Bob's classical mixture $p_BC+(1-p_B)D$, Alice's pure strategy $U$ earns the pay-off of $\sigma=p_B(U\otimes C)\rho(U\otimes C)^\dagger+(1-p_B)(U\otimes D)\rho(U\otimes D)^\dagger$ (6.61).
--
--   **Formalization Note** Eqs. (6.63)-(6.64) print the Chicken values $A_{CD}=B_{DC}=8$, $A_{DC}=B_{CD}=2$; Fig. 6.8, the text below it and Example 6.7 all require the figure's values, which are used. Outcome probabilities are the real part of $\mathrm{tr}[\pi_{xy}\sigma]$ (real for Hermitian $\sigma$).
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Section 6.4, Eqs. (6.8)-(6.22), pp. 108-110; (6.27), p. 110; (6.31), p. 111; (6.38), p. 112; (6.48)-(6.49), p. 114; (6.54), (6.61), p. 116; Fig. 6.8, p. 117

import Mathlib
import Definitions.hex_62.hex_b3.Def_EisertEntQIT_QuantumGames_GameTheory

open scoped Kronecker Matrix

namespace EisertEntQIT.QuantumGames

/-!
# The two-qubit quantum binary-choice game

J. Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Section 6.4,
pp. 108-118 (PDF 118-128).

`H = C² ⊗ C²` with computational basis indexed by `Fin 2 × Fin 2` (Alice's qubit first; `0 = |0⟩`,
`1 = |1⟩`). A local strategy of a player is a `2 × 2` complex matrix `U` acting on his qubit; the
pair `(U_A, U_B)` turns the initial state `ρ` into `σ = (U_A ⊗ U_B) ρ (U_A ⊗ U_B)†` (6.9). The arbiter
measures in the basis `ψ_xy = (X_x ⊗ X_y) ψ₀`, `x, y ∈ {C, D}` (index `0 = C`, `1 = D`), and pays
`A_xy` to Alice and `B_xy` to Bob (6.16)-(6.17).
-/

/-- An operator on one qubit (a local strategy is represented by its matrix, `E ≃ U`). -/
abbrev Op := Matrix (Fin 2) (Fin 2) ℂ

/-- An operator on `C² ⊗ C²` (a density matrix, a projector, a two-qubit gate). -/
abbrev TwoQubitOp := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- A vector of `C² ⊗ C²`. -/
abbrev TwoQubitVec := Fin 2 × Fin 2 → ℂ

/-- The classical strategy **cooperation** `C ≃ 1`, Eq. (6.18), p. 109. -/
def opC : Op := 1

/-- The classical strategy **defection** `D ≃ [[0, 1], [−1, 0]]` (a spin flip), Eq. (6.18), p. 109. -/
def opD : Op := !![0, 1; -1, 0]

/-- The classical strategies by outcome label: `0 ↦ C`, `1 ↦ D`. -/
def classicalOp : Fin 2 → Op := ![opC, opD]

/-- The initial vector `|ψ_CC⟩ = (|00⟩ + i|11⟩)/√2`, Eq. (6.11), p. 108. -/
noncomputable def psiCC : TwoQubitVec :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    ((Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) : TwoQubitVec) +
      Complex.I • (Pi.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ) : TwoQubitVec))

/-- The rank-one operator `|v⟩⟨v|`. -/
def projector (v : TwoQubitVec) : TwoQubitOp :=
  Matrix.vecMulVec v (star v)

/-- The final state `σ = (U ⊗ V) ρ (U ⊗ V)†` after Alice applies `U` and Bob applies `V`,
Eq. (6.9), p. 108. -/
def localAction (ρ : TwoQubitOp) (U V : Op) : TwoQubitOp :=
  (U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ

/-- The measurement vectors `|ψ_xy⟩ = (X_x ⊗ X_y)|ψ₀⟩` with `X_0 = C`, `X_1 = D`: Eqs. (6.56)-(6.59),
p. 116. For `ψ₀ = ψ_CC` they are the vectors (6.12)-(6.15), p. 108, up to a sign
(`(C ⊗ D)ψ_CC = −ψ_CD`, `(D ⊗ C)ψ_CC = −ψ_DC`), so the projectors `π_xy` coincide. -/
def outcomeVec (ψ₀ : TwoQubitVec) (x y : Fin 2) : TwoQubitVec :=
  (classicalOp x ⊗ₖ classicalOp y) *ᵥ ψ₀

/-- The outcome probability `tr[π_xy σ]` with `π_xy = |ψ_xy⟩⟨ψ_xy|` (real part of the trace). -/
noncomputable def outcomeProb (ψ₀ : TwoQubitVec) (σ : TwoQubitOp) (x y : Fin 2) : ℝ :=
  (Matrix.trace (projector (outcomeVec ψ₀ x y) * σ)).re

/-- The **expected pay-off** `Σ_{x,y} T_xy tr[π_xy σ]` of the final state `σ` for a pay-off table
`T` (`T x y` is the pay-off at outcome `xy`), Eqs. (6.16)-(6.17), p. 109. -/
noncomputable def expectedPayoff (ψ₀ : TwoQubitVec) (T : Fin 2 → Fin 2 → ℝ) (σ : TwoQubitOp) :
    ℝ :=
  ∑ x, ∑ y, T x y * outcomeProb ψ₀ σ x y

/-- The expected pay-off of the pure strategies `(U, V)` in the game with initial state
`ρ = |ψ₀⟩⟨ψ₀|`: `T` evaluated on `σ = (U ⊗ V)ρ(U ⊗ V)†`. -/
noncomputable def payoff (ψ₀ : TwoQubitVec) (T : Fin 2 → Fin 2 → ℝ) (U V : Op) : ℝ :=
  expectedPayoff ψ₀ T (localAction (projector ψ₀) U V)

/-- **Prisoners' Dilemma**, Alice's table, Eqs. (6.20)-(6.21), p. 109:
`A_CC = 3`, `A_CD = 0`, `A_DC = 5`, `A_DD = 1`. -/
def pdTableA : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![5, 1]]

/-- **Prisoners' Dilemma**, Bob's table, Eqs. (6.20)-(6.21), p. 109:
`B_CC = 3`, `B_CD = 5`, `B_DC = 0`, `B_DD = 1`. -/
def pdTableB : Fin 2 → Fin 2 → ℝ := ![![3, 5], ![0, 1]]

/-- **Chicken game**, Alice's table, Fig. 6.8, p. 117: `A_CC = 6`, `A_CD = 2`, `A_DC = 8`, `A_DD = 0`.

**Formalization Note** Eqs. (6.63)-(6.64) print `A_CD = 8`, `A_DC = 2`; the pay-off matrix of
Fig. 6.8 (`(C, D) ↦ (2, 8)`, `(D, C) ↦ (8, 2)`), the text below it (pure equilibria `(C, D)` and
`(D, C)`, mixed equilibrium with pay-off 4) and Example 6.7 (`P_B(D, Q) = 8`, `P_B(D, C) = 2`) all
require the figure's values, which are used here. -/
def chickenTableA : Fin 2 → Fin 2 → ℝ := ![![6, 2], ![8, 0]]

/-- **Chicken game**, Bob's table, Fig. 6.8, p. 117: `B_CC = 6`, `B_CD = 8`, `B_DC = 2`, `B_DD = 0`
(see `chickenTableA` for the reading of Eqs. (6.63)-(6.64)). -/
def chickenTableB : Fin 2 → Fin 2 → ℝ := ![![6, 8], ![2, 0]]

/-- Alice's pay-off `P_A(U_A, U_B)` in the quantum Prisoners' Dilemma with initial state
`ρ = |ψ_CC⟩⟨ψ_CC|` (Sections 6.4.1-6.4.2). -/
noncomputable def pdPayoffA : Op → Op → ℝ := payoff psiCC pdTableA

/-- Bob's pay-off `P_B(U_A, U_B)` in the quantum Prisoners' Dilemma with initial state `ψ_CC`. -/
noncomputable def pdPayoffB : Op → Op → ℝ := payoff psiCC pdTableB

/-- Alice's pay-off `P_A(U_A, U_B)` in the quantum Chicken game with initial state `ψ_CC`
(Section 6.4.3). -/
noncomputable def chickenPayoffA : Op → Op → ℝ := payoff psiCC chickenTableA

/-- Bob's pay-off `P_B(U_A, U_B)` in the quantum Chicken game with initial state `ψ_CC`. -/
noncomputable def chickenPayoffB : Op → Op → ℝ := payoff psiCC chickenTableB

/-- The one-parameter rotation `U(θ) = [[cos(θ/2), sin(θ/2)], [−sin(θ/2), cos(θ/2)]]`,
Eq. (6.22), p. 110 (= Eq. (6.65), p. 118). -/
noncomputable def rot (θ : ℝ) : Op :=
  !![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ); -(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- The two-parameter matrix
`U(θ, φ) = [[e^{iφ} cos(θ/2), sin(θ/2)], [−sin(θ/2), e^{−iφ} cos(θ/2)]]`, Eq. (6.27), p. 110
(= Eq. (6.67), p. 118). -/
noncomputable def twoParam (θ φ : ℝ) : Op :=
  !![Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ);
     -(Real.sin (θ / 2) : ℂ), Complex.exp (-((φ : ℂ) * Complex.I)) * (Real.cos (θ / 2) : ℂ)]

/-- The strategy set `S^(6.1) = {U(θ) : θ ∈ [0, π]}`, Example 6.1, p. 110. -/
def S61 : Set Op := {U | ∃ θ ∈ Set.Icc 0 Real.pi, U = rot θ}

/-- The strategy set `S^(6.2) = {U(θ, φ) : θ ∈ [0, π], φ ∈ [0, π/2]}`, Example 6.2, p. 110. -/
def S62 : Set Op := {U | ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Icc 0 (Real.pi / 2), U = twoParam θ φ}

/-- The strategy set `S^(6.3)` of all local unitary operations (the unitary `2 × 2` matrices),
Example 6.3, p. 112. -/
def S63 : Set Op := {U | U ∈ Matrix.unitaryGroup (Fin 2) ℂ}

/-- The strategy `Q ≃ [[i, 0], [0, −i]]`, Eq. (6.31), p. 111. -/
def opQ : Op := !![Complex.I, 0; 0, -Complex.I]

/-- The strategy `M ≃ (1/√2) [[i, 1], [−1, −i]]`, Eq. (6.54), p. 116. -/
noncomputable def opM : Op := ((Real.sqrt 2 : ℂ)⁻¹) • !![Complex.I, 1; -1, -Complex.I]

/-- The final state of a pair of **mixed strategies**, Eq. (6.38), p. 112:
`σ = Σ_{i,j} p_A⁽ⁱ⁾ p_B⁽ʲ⁾ (U_A⁽ⁱ⁾ ⊗ U_B⁽ʲ⁾) ρ (U_A⁽ⁱ⁾ ⊗ U_B⁽ʲ⁾)†`. -/
noncomputable def mixedFinalState {SA SB : Set Op} (ρ : TwoQubitOp) (μ : MixedStrategy SA)
    (ν : MixedStrategy SB) : TwoQubitOp :=
  μ.weights.sum fun U p => ν.weights.sum fun V q => (((p * q : ℝ)) : ℂ) • localAction ρ U V

/-- The expected pay-off (table `T`) of a pair of mixed strategies in the game with initial state
`|ψ₀⟩⟨ψ₀|`: `T` evaluated on the final state (6.38). -/
noncomputable def mixedPayoff (ψ₀ : TwoQubitVec) (T : Fin 2 → Fin 2 → ℝ) {SA SB : Set Op}
    (μ : MixedStrategy SA) (ν : MixedStrategy SB) : ℝ :=
  expectedPayoff ψ₀ T (mixedFinalState (projector ψ₀) μ ν)

/-- The map of Alice's mixed strategy alone (Bob does nothing):
`ρ ↦ Σ_i p_A⁽ⁱ⁾ (U_A⁽ⁱ⁾ ⊗ 1_B) ρ (U_A⁽ⁱ⁾ ⊗ 1_B)†`, Eq. (6.49), p. 114. -/
noncomputable def aliceMixedMap {S : Set Op} (ρ : TwoQubitOp) (μ : MixedStrategy S) : TwoQubitOp :=
  μ.weights.sum fun U p => (p : ℂ) • localAction ρ U 1

/-- The map of Bob's mixed strategy alone: `ρ ↦ Σ_j p_B⁽ʲ⁾ (1_A ⊗ U_B⁽ʲ⁾) ρ (1_A ⊗ U_B⁽ʲ⁾)†`. -/
noncomputable def bobMixedMap {S : Set Op} (ρ : TwoQubitOp) (ν : MixedStrategy S) : TwoQubitOp :=
  ν.weights.sum fun V q => (q : ℂ) • localAction ρ 1 V

/-- Alice's mixed strategy **realizes `R`**, the map `ρ ↦ 1/4` of Eq. (6.48), p. 114, on the
initial state: `Σ_i p_A⁽ⁱ⁾ (U_A⁽ⁱ⁾ ⊗ 1_B) ρ (U_A⁽ⁱ⁾ ⊗ 1_B)† = 1/4` (Eq. (6.49)). -/
def RealizesRA {S : Set Op} (ψ₀ : TwoQubitVec) (μ : MixedStrategy S) : Prop :=
  aliceMixedMap (projector ψ₀) μ = (1 / 4 : ℂ) • (1 : TwoQubitOp)

/-- Bob's mixed strategy **realizes `R`**: `Σ_j p_B⁽ʲ⁾ (1_A ⊗ U_B⁽ʲ⁾) ρ (1_A ⊗ U_B⁽ʲ⁾)† = 1/4`. -/
def RealizesRB {S : Set Op} (ψ₀ : TwoQubitVec) (ν : MixedStrategy S) : Prop :=
  bobMixedMap (projector ψ₀) ν = (1 / 4 : ℂ) • (1 : TwoQubitOp)

/-- Alice's expected pay-off (table `T`) when she plays the pure strategy `U` and Bob plays the
classical mixed strategy `E_B = p_B C + (1 − p_B) D`, Eq. (6.61), p. 116: `T` evaluated on
`σ = p_B (U ⊗ C)ρ(U ⊗ C)† + (1 − p_B)(U ⊗ D)ρ(U ⊗ D)†`, `ρ = |ψ₀⟩⟨ψ₀|`. -/
noncomputable def payoffVsClassicalMix (ψ₀ : TwoQubitVec) (T : Fin 2 → Fin 2 → ℝ) (U : Op)
    (pB : ℝ) : ℝ :=
  expectedPayoff ψ₀ T
    ((pB : ℂ) • localAction (projector ψ₀) U opC +
      ((1 - pB : ℝ) : ℂ) • localAction (projector ψ₀) U opD)

end EisertEntQIT.QuantumGames


