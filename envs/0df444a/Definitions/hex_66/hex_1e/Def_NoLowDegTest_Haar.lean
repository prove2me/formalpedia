-- Prove2me | Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
-- name    : NoLowDegTest_Haar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:36.631291+00:00
-- url     : https://prove2.me/theorems/661e6e2c-4b37-534c-909a-0ff9022ef067
-- title:
--   The Haar measure on pure states, $\rho^t_{\mathrm{Haar}}$, $\eta_\varepsilon(\mathcal P)$ and the flat states $P_{\mathrm{flat}}$
-- statement:
--   - **Haar measure on pure states** of $\mathbb C^\iota$ ($\iota$ finite, nonempty): the law of $U|i_0\rangle$ for $U$ Haar-distributed on the unitary group $U(\mathbb C^\iota)$ (the published normalized Haar measure `haarU`), a probability measure on vectors concentrated on the unit sphere; it is the unitarily invariant law and does not depend on $i_0$. For empty $\iota$ it is the zero measure (no pure states).
--   - $\rho^t_{\mathrm{Haar}}=\mathbb E_{|\vartheta\rangle\sim\mathrm{Haar}}|\vartheta\rangle\langle\vartheta|^{\otimes t}$ (p. 12), entrywise integrals.
--   - $\eta_\varepsilon(\mathcal P)=\Pr_{|\psi\rangle\sim\mathrm{Haar}}[\exists\phi\in\mathcal P:\ |\langle\psi|\phi\rangle|^2\ge1-\varepsilon]$ (p. 13), which equals $\Pr[\max_{\phi\in\mathcal P}|\langle\psi|\phi\rangle|^2\ge1-\varepsilon]$ when the maximum is attained (finite $\mathcal P$).
--   - The flat state $|\theta\rangle=n^{-1/2}\sum_je^{i\theta_j}|j\rangle$, $\theta\in\mathbb R^n$ (Lemma 3.13, p. 14).
--
--   **Formalization Note** Definition 3.6 ($\mathcal Q$ is an $\varepsilon$-approximate $t$-design iff $D_{\mathrm{tr}}(\rho^t_{\mathcal Q},\rho^t_{\mathrm{Haar}})\le\varepsilon$) is used unfolded in the statements. The integrand of $\rho^t_{\mathrm{Haar}}$ is a polynomial, bounded on the unit sphere where the measure lives, so it is integrable. The column map $U\mapsto U|i_0\rangle$ is continuous, hence measurable, so the pushforward is not degenerate.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Section 3.2, pp. 12-14

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix MeasureTheory

/-!
The Haar measure on pure states, the Haar moment `ρ^t_Haar`, the Haar mass `η_ε(P)` of the
`ε`-neighbourhood of a set of states, and the flat-amplitude states `P_flat` of Alrabiah,
Arunachalam, Grewal and Wright, *No low-degree tests for quantum states* (arXiv:2608.00265v1),
Section 3.2 (pp. 12-14).

The Haar measure on the unitary group is the published `QAdvFew.PoQOracle.Supplement.haarU`
(normalized Haar measure on `Matrix.unitaryGroup ι ℂ`).
-/

namespace NoLowDegTest

open Classical in
/-- The Haar measure on pure states of `ℂ^ι` ("`|ψ⟩ ∼ Haar`", p. 12): the law of the column
`U|i₀⟩` of a Haar-random unitary `U`, as a measure on vectors `ι → ℂ` (concentrated on unit
vectors). It is the unitarily invariant probability measure on the unit sphere of `ℂ^ι`, and does
not depend on the column `i₀`. For empty `ι` there is no pure state and the measure is `0`. -/
noncomputable def haarState (ι : Type) [Fintype ι] [DecidableEq ι] : Measure (ι → ℂ) :=
  if h : Nonempty ι then
    (QAdvFew.PoQOracle.Supplement.haarU ι).map
      (fun U : Matrix.unitaryGroup ι ℂ => fun i => (U : Matrix ι ι ℂ) i (Classical.choice h))
  else 0

/-- The `t`-th Haar moment `ρ^t_Haar = E_{|ϑ⟩∼Haar} |ϑ⟩⟨ϑ|^{⊗t}` (p. 12), entrywise. -/
noncomputable def rhoHaar (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  fun a b => ∫ ψ, proj (tensorPow ψ t) a b ∂(haarState ι)

/-- `η_ε(P) = Pr_{|ψ⟩∼Haar}[max_{|φ⟩∈P} |⟨ψ|φ⟩|² ≥ 1 − ε]` (p. 13), the Haar mass of the
`ε`-neighbourhood of `P`, written as the event `∃ φ ∈ P, |⟨ψ|φ⟩|² ≥ 1 − ε` (for the finite sets
`P_C` the maximum is attained). -/
noncomputable def eta (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (P : Set (ι → ℂ)) : ℝ :=
  (haarState ι {ψ | ∃ φ ∈ P, 1 - ε ≤ ‖braket ψ φ‖ ^ 2}).toReal

/-- The flat-amplitude state `|θ⟩ = n^{-1/2} ∑_j e^{iθ_j} |j⟩` of `P_flat` (Lemma 3.13, p. 14). -/
noncomputable def flatState {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun j => ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)

end NoLowDegTest


