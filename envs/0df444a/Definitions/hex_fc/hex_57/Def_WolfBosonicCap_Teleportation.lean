-- Prove2me | Definitions.hex_fc.hex_57.Def_WolfBosonicCap_Teleportation
-- name    : WolfBosonicCap_Teleportation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:44.270474+00:00
-- url     : https://prove2.me/theorems/fc577c6a-708b-533c-b78d-dad06b45cac5
-- title:
--   Standard teleportation protocol through a bipartite state with displacement matrix $\sqrt2X$
-- statement:
--   The resource $\omega$ is a state of Alice's modes $A$ and Bob's modes $B$. Bob teleports a state $\rho$ of $N_B$ modes.
--
--   1. **Bob's measurement.** Bob mixes each input mode $j$ with his resource mode $j$ on a 50:50 beam splitter, measures $Q$ on one port and $P$ on the other, and gets $m\in\mathbb R^{2N_B}$. The values are the eigenvalues of $(Q_{\mathrm{in},j}+Q_{B,j})/\sqrt2$ and $(P_{\mathrm{in},j}-P_{B,j})/\sqrt2$. The measurement has generalized eigenvectors
--   $$|\Psi_m\rangle=(W_{\sqrt2\sigma m}\otimes\mathbb 1)\sum_n(-1)^{|n|}|n\rangle_{\mathrm{in}}|n\rangle_B,\qquad\int|\Psi_m\rangle\langle\Psi_m|\,\frac{dm}{\pi^{N_B}}=\mathbb 1 .$$
--   2. **Alice's conditional state.** For outcome $m$ (density with respect to $dm$) it is
--   $$\rho_A(m)=\pi^{-N_B}\langle\Psi_m|\rho\otimes\omega|\Psi_m\rangle=\pi^{-N_B}\sum_{b,b'}(-1)^{|b|+|b'|}\big(W_\eta^\dagger\rho W_\eta\big)_{bb'}\,\omega_{(\cdot,b),(\cdot,b')},\qquad \eta=\sqrt2\sigma m .$$
--   3. **Displacement and output.** Alice shifts her first moments by $\delta(m)=\sqrt2X^Tm$, so that $\sqrt2X$ is the matrix of displacement transformations, in the transpose convention of Eq. (2). The output is
--   $$T_G(\rho)=\int W_{\sigma\delta(m)}\,\rho_A(m)\,W_{\sigma\delta(m)}^\dagger\,dm .$$
--
--   **Formalization Note** The text does not fix the beam-splitter and homodyne sign conventions. They are chosen so that the protocol yields $\Lambda=\mathrm{diag}(1,-1,\dots)$ in Eq. (5) as printed. The integral is entrywise (Lebesgue); the standard choice is $X=\mathbb 1$, gain $\sqrt2$.
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, pp. 1–2 (standard teleportation protocol [8], Eqs. (3)–(5))

import Mathlib
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite

/-!
# The standard teleportation protocol through a bipartite resource state

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
pp. 1–2 (standard protocol [8], Eqs. (3)–(5)).

The resource `ω` is a state of Alice's modes `A` and Bob's modes `B`; Bob teleports a state `ρ`
of `N_B` modes (labelled like `B`).

1. For each mode `j` Bob mixes the input mode `j` with his resource mode `j` on a 50:50 beam
   splitter and measures `Q` on one output port and `P` on the other. The outcomes
   `m = (m_{Q_j}, m_{P_j})_j ∈ ℝ^{2N_B}` are the eigenvalues of the commuting quadratures
   `(Q_in,j + Q_B,j)/√2` and `(P_in,j − P_B,j)/√2`. This measurement has the generalized
   eigenvectors `|Ψ_m⟩ = (W_{η(m)} ⊗ 𝟙)|Φ'⟩`, `Φ' = ∑_n (−1)^{|n|}|n⟩_in|n⟩_B`,
   `η(m) = √2 σ m`, normalized by `∫ |Ψ_m⟩⟨Ψ_m| dm / π^{N_B} = 𝟙`.
   Alice's unnormalized conditional state is
   `ρ_A(m) = π^{−N_B} ⟨Ψ_m|(ρ ⊗ ω)|Ψ_m⟩
          = π^{−N_B} ∑_{b,b'} (−1)^{|b|+|b'|} (W_η† ρ W_η)_{bb'} ω_{(·,b),(·,b')}` (`bellConditional`).
2. Bob sends `m`; Alice shifts the first moments of her modes by `δ(m) = √2 Xᵀ m` (the
   displacement `W_{σδ}`; "`√2X` is the matrix of displacement transformations", in the transpose
   convention of Eq. (2)), and the outcomes are averaged:
   `T_G(ρ) = ∫ W_{σδ(m)} ρ_A(m) W_{σδ(m)}† dm` (`teleportOut`, entrywise Lebesgue integral).

With these conventions the protocol has `χ_out(ξ) = χ_in(Xξ) χ_ω(ξ ⊕ ΛXξ)`,
`Λ = diag(1, −1, 1, −1, …)`, as printed in Eq. (5) (the claim of the mission's goal); the
standard choice is `X = 𝟙` (gain `√2`).
-/

noncomputable section

open scoped ComplexConjugate
open Matrix

namespace WolfBosonicCap

attribute [local instance] Classical.propDecidable

/-- `U X U†`: `(UXU†)ᵢⱼ = ∑ₖ Uᵢₖ ∑ₗ Xₖₗ conj(Uⱼₗ)`. -/
def conjOp {I : Type} (U X : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => ∑' k, U i k * ∑' l, X k l * conj (U j l)

/-- The parity `(−1)^{|n|}` of a Fock basis vector, `|n| = ∑ⱼ nⱼ`. -/
def parity {B : Type} [Fintype B] (n : Fock B) : ℂ := (-1 : ℂ) ^ (∑ j, n j)

/-- `η(m) = √2 σ m`: the displacement of the Bell vector `Ψ_m` for homodyne outcomes `m`. -/
def bellShift {B : Type} [Fintype B] (m : Phase B → ℝ) : Phase B → ℝ :=
  Real.sqrt 2 • (symplecticForm B).mulVec m

/-- Alice's unnormalized conditional state `ρ_A(m)` for Bob's outcome `m` (density w.r.t. Lebesgue
measure on `ℝ^{2N_B}`). -/
def bellConditional {A B : Type} [Fintype A] [Fintype B] (ω : Op (A ⊕ B)) (ρ : Op B)
    (m : Phase B → ℝ) : Op A :=
  fun a a' => ((Real.pi : ℂ) ^ Fintype.card B)⁻¹ *
    ∑' b : Fock B, ∑' b' : Fock B, parity b * parity b' *
      conjOp (weyl (-(bellShift m))) ρ b b' * splitOp ω (a, b) (a', b')

/-- Alice's mean shift `δ(m) = √2 Xᵀ m` for the outcome `m`. -/
def aliceShift {A B : Type} [Fintype A] [Fintype B] (X : Matrix (Phase B) (Phase A) ℝ)
    (m : Phase B → ℝ) : Phase A → ℝ :=
  Real.sqrt 2 • Xᵀ.mulVec m

/-- The teleportation channel `T_G(ρ) = ∫ W_{σδ(m)} ρ_A(m) W_{σδ(m)}† dm` of the standard protocol
through the resource `ω` with displacement matrix `√2X`. -/
def teleportOut {A B : Type} [Fintype A] [Fintype B] (ω : Op (A ⊕ B))
    (X : Matrix (Phase B) (Phase A) ℝ) (ρ : Op B) : Op A :=
  fun a a' => ∫ m : Phase B → ℝ,
    conjOp (weyl ((symplecticForm A).mulVec (aliceShift X m))) (bellConditional ω ρ m) a a'

end WolfBosonicCap


