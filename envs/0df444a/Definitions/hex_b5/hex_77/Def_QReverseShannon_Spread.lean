-- Prove2me | Definitions.hex_b5.hex_77.Def_QReverseShannon_Spread
-- name    : QReverseShannon_Spread
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:31.968638+00:00
-- url     : https://prove2.me/theorems/b577836c-eec6-5ae3-8e65-dc517f8061c2
-- title:
--   Entanglement spread $\Delta(\sigma)=H_0(\sigma)-H_\infty(\sigma)$, the smoothed spread $\Delta_\varepsilon$, and $H_{0,\varepsilon}$, $H_{\infty,\varepsilon}$
-- statement:
--   $H_0(\sigma)=\log_2\mathrm{rank}\,\sigma$, $H_\infty(\sigma)=-\log_2\|\sigma\|_\infty$, $\Delta(\sigma)=H_0(\sigma)-H_\infty(\sigma)$; $\Delta_\varepsilon(\rho)=\min\{\Delta(\sigma):0\le\sigma\le\rho,\ \mathrm{Tr}\,\sigma\ge1-\varepsilon\}$; $H_{0,\varepsilon}(\rho)=\log_2\min\{\mathrm{rank}\,\sigma:\dots\}$ and $H_{\infty,\varepsilon}(\rho)=-\log_2\min\{\|\sigma\|_\infty:\dots\}$ over the same $\sigma$ (pp. 11-12). $\|\sigma\|_\infty$ is the largest absolute eigenvalue.
--
--   **Formalization Note.** The minima are infima; for a state $\rho$ and $0\le\varepsilon<1$ the set is nonempty, excludes $\sigma=0$, and $\Delta$ is bounded below by $\log_2(1-\varepsilon)$ on it.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. II-C, pp. 11-12

import Definitions.hex_de.hex_1c.Def_QReverseShannon_Quantum

/-!
# Entanglement spread `Δ`, `Δ_ε`, `H_{0,ε}`, `H_{∞,ε}`

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Sec. II-C, pp. 11-12:

"A more precise and general way to define entanglement spread for any bipartite state `|ψ⟩` is
(following [52]) as `Δ(ψ^A) = H₀(ψ^A) − H_∞(ψ^A)`, where `H₀(ρ) = log rank ρ` and
`H_∞(ρ) = −log ‖ρ‖_∞`. … Ref. [52] also defined an ε-smoothed version of entanglement spread by
`Δ_ε(ρ) = min{Δ(σ) : 0 ≤ σ ≤ ρ, Tr σ ≥ 1 − ε}` … We can similarly define
`H_{0,ε}(ρ) := log min{rank σ : 0 ≤ σ ≤ ρ, Tr σ ≥ 1 − ε}` and
`H_{∞,ε}(ρ) := −log min{‖σ‖_∞ : 0 ≤ σ ≤ ρ, Tr σ ≥ 1 − ε}`."

`Δ` is applied to subnormalized nonzero operators `σ` (in `Δ_ε`) and to normalized states (`Δ₀` of
Lemma 6, where `Δ₀(σ) = Δ(σ)` for a state `σ`, since `0 ≤ σ' ≤ σ` and `Tr σ' ≥ 1 = Tr σ` force
`σ' = σ`). log is base 2.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace QReverseShannon

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `‖σ‖_∞`, the largest absolute eigenvalue of a Hermitian `σ` (the operator norm); `0` on a
non-Hermitian matrix, which never occurs below (every argument is positive semidefinite). -/
noncomputable def opNormInf (σ : Matrix X X ℂ) : ℝ :=
  if h : σ.IsHermitian then ⨆ i, |h.eigenvalues i| else 0

/-- `H₀(σ) = log₂ rank σ`. -/
noncomputable def H0 (σ : Matrix X X ℂ) : ℝ := Real.logb 2 σ.rank

/-- `H_∞(σ) = −log₂ ‖σ‖_∞`. -/
noncomputable def Hinf (σ : Matrix X X ℂ) : ℝ := -Real.logb 2 (opNormInf σ)

/-- **Entanglement spread** `Δ(σ) = H₀(σ) − H_∞(σ) = log₂ rank σ + log₂ ‖σ‖_∞` (p. 11), for a
nonzero positive semidefinite `σ`. -/
noncomputable def Delta (σ : Matrix X X ℂ) : ℝ := H0 σ - Hinf σ

/-- The smoothing set `{σ : 0 ≤ σ ≤ ρ, Tr σ ≥ 1 − ε}` (Loewner order). -/
def smoothSet (ρ : Matrix X X ℂ) (ε : ℝ) : Set (Matrix X X ℂ) :=
  {σ | σ.PosSemidef ∧ (ρ - σ).PosSemidef ∧ 1 - ε ≤ (σ.trace).re}

/-- **Smoothed spread** `Δ_ε(ρ) = min{Δ(σ) : 0 ≤ σ ≤ ρ, Tr σ ≥ 1 − ε}` (p. 11). For a state `ρ` and
`0 ≤ ε < 1` the set is nonempty (`σ = ρ`), contains no zero operator, and is bounded below by
`log₂(1 − ε)` (`rank σ · ‖σ‖_∞ ≥ Tr σ`), so the infimum is finite. -/
noncomputable def DeltaEps (ρ : Matrix X X ℂ) (ε : ℝ) : ℝ :=
  sInf (Delta '' smoothSet ρ ε)

/-- `H_{0,ε}(ρ) = log₂ min{rank σ : 0 ≤ σ ≤ ρ, Tr σ ≥ 1 − ε}` (p. 11). -/
noncomputable def H0Eps (ρ : Matrix X X ℂ) (ε : ℝ) : ℝ :=
  Real.logb 2 (sInf ((fun σ : Matrix X X ℂ => (σ.rank : ℝ)) '' smoothSet ρ ε))

/-- `H_{∞,ε}(ρ) = −log₂ min{‖σ‖_∞ : 0 ≤ σ ≤ ρ, Tr σ ≥ 1 − ε}` (p. 11). -/
noncomputable def HinfEps (ρ : Matrix X X ℂ) (ε : ℝ) : ℝ :=
  -Real.logb 2 (sInf (opNormInf '' smoothSet ρ ε))

end QReverseShannon


