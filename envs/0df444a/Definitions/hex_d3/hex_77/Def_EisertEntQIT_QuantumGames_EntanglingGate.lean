-- Prove2me | Definitions.hex_d3.hex_77.Def_EisertEntQIT_QuantumGames_EntanglingGate
-- name    : EisertEntQIT_QuantumGames_EntanglingGate
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:24.575522+00:00
-- url     : https://prove2.me/theorems/d3771ec0-1400-5e80-b9ba-b0794dd3cfc1
-- title:
--   Example 6.5, Eqs. (6.55)-(6.61) — entangling gate $J(\gamma)$, initial state $J(\gamma)|00\rangle$ and Alice's max-min pay-off $m(\gamma)$ (corrected: $J=\exp(i\frac\gamma2D\otimes D)$)
-- statement:
--   * $J(\gamma)=\exp\!\big(i\tfrac\gamma2\,D\otimes D\big)$ (matrix exponential), $|\psi(\gamma)\rangle=J(\gamma)|00\rangle$ (6.55); the measurement vectors are $(X_x\otimes X_y)J(\gamma)|00\rangle$ (6.56)-(6.59).
--   * Alice's guaranteed pay-off with $U$ in the Prisoners' Dilemma with initial state $\psi(\gamma)$ against Bob's classical mixtures: $g_\gamma(U)=\inf_{p_B\in[0,1]}P_A(U,p_BC+(1-p_B)D)$.
--   * The max-min pay-off (6.61): $m(\gamma)=\sup_{U\in S^{(6.2)}}g_\gamma(U)$.
--
--   **Formalization Note** (correction of (6.55)) The text prints $J=\exp(i\gamma D\otimes D)$. As $(D\otimes D)^2=\mathbb 1$ this gives $J|00\rangle=\cos\gamma|00\rangle+i\sin\gamma|11\rangle$, a product state at $\gamma=\pi/2$, contradicting "the case $\gamma=\pi/2$ corresponds to the above case with a maximally entangled initial state", $m(\pi/2)=3$ and $\Gamma=\arcsin(1/\sqrt5)$. The factor $\frac12$ of the source paper [E6] (Eisert, Wilkens, Lewenstein 1999) gives $J(\gamma)|00\rangle=\cos\frac\gamma2|00\rangle+i\sin\frac\gamma2|11\rangle$: $|00\rangle$ at $\gamma=0$ and $\psi_{CC}$ at $\gamma=\pi/2$. The minimum and maximum of (6.61) are an infimum over a nonempty bounded set (attained: the pay-off is affine in $p_B$) and a supremum over a nonempty set bounded by 5 (attained: $S^{(6.2)}$ is compact).
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.5, Eqs. (6.55)-(6.61), p. 116

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

open scoped Kronecker Matrix

namespace EisertEntQIT.QuantumGames

/-!
# The unfair Prisoners' Dilemma with a variable initial entanglement (Example 6.5)

J. Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Example 6.5,
pp. 116-117 (PDF 126-127), Eqs. (6.55)-(6.61).
-/

/-- The entangling gate `J(γ) = exp(i (γ/2) D ⊗ D)` (matrix exponential on `C² ⊗ C²`).

**Formalization Note** (correction of Eq. (6.55), p. 116) The text prints `J = exp(iγ D ⊗ D)`.
Since `(D ⊗ D)² = 1`, that gate gives `J|00⟩ = cos γ |00⟩ + i sin γ |11⟩`, which is a *product*
state at `γ = π/2`, contradicting the sentence "the case `γ = π/2` corresponds to the above case
with a maximally entangled initial state" and the values `m(π/2) = 3`, `Γ = arcsin(1/√5)` of the
example. With the factor `1/2` of the source paper [E6] (Eisert, Wilkens, Lewenstein 1999),
`J(γ)|00⟩ = cos(γ/2)|00⟩ + i sin(γ/2)|11⟩`, which is `|00⟩` at `γ = 0` and `ψ_CC` of (6.11) at
`γ = π/2`, as the text states. -/
noncomputable def entanglingGate (γ : ℝ) : TwoQubitOp :=
  NormedSpace.exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • (opD ⊗ₖ opD))

/-- The product vector `|00⟩`. -/
def ket00 : TwoQubitVec := Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ)

/-- The initial vector `|ψ(γ)⟩ = J(γ)|00⟩`, Eq. (6.55), p. 116; the measurement vectors are
`(X_x ⊗ X_y) J(γ)|00⟩` (Eqs. (6.56)-(6.59), `outcomeVec`). -/
noncomputable def psiGamma (γ : ℝ) : TwoQubitVec :=
  entanglingGate γ *ᵥ ket00

/-- The pay-off Alice is guaranteed with the pure strategy `U` in the Prisoners' Dilemma with
initial state `J(γ)|00⟩` when Bob plays an arbitrary classical mixture `p_B C + (1 − p_B) D`,
`p_B ∈ [0, 1]`: the inner minimum of Eq. (6.61), p. 116 (an infimum of a nonempty set of
pay-offs bounded below by `0`; it is attained, the pay-off being affine in `p_B`). -/
noncomputable def guaranteedPayoff (γ : ℝ) (U : Op) : ℝ :=
  sInf (payoffVsClassicalMix (psiGamma γ) pdTableA U '' Set.Icc 0 1)

/-- The **max-min pay-off** `m(γ) = max_{E_A ∈ S^(6.2)} min_{E_B = p_B C + (1 − p_B) D} P_A(E_A, E_B)`,
Eq. (6.61), p. 116 (the supremum over `S^(6.2)` of a nonempty set bounded above by `5`; it is
attained, `S^(6.2)` being compact). -/
noncomputable def maxminPayoff (γ : ℝ) : ℝ :=
  sSup (guaranteedPayoff γ '' S62)

end EisertEntQIT.QuantumGames


