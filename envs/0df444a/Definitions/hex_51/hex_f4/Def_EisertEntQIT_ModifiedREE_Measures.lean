-- Prove2me | Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures
-- name    : EisertEntQIT_ModifiedREE_Measures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:30.572479+00:00
-- url     : https://prove2.me/theorems/51f48077-d57a-548d-9f67-4e7c08ec325a
-- title:
--   Relative entropies of entanglement $E_R$, $B_R$, the modified $E_M$, $B_M$ (2.28)–(2.29), $E_G$ (2.41) and $E_\mu$ (2.42)
-- statement:
--   With $S(\sigma\|\rho)=\operatorname{tr}[\sigma(\log_2\sigma-\log_2\rho)]$ (Eq. (7.7)), $+\infty$ when $\operatorname{supp}\sigma\not\subseteq\operatorname{supp}\rho$ (the published `WildeQIT.QMemory.qRelEntropy`):
--
--   * $E_R(\sigma)=\min_{\rho\in\mathcal D(\mathcal H)}S(\sigma\|\rho)$ (2.9) and $B_R(\sigma)=\min_{\rho\in\mathcal P(\mathcal H)}S(\sigma\|\rho)$ (2.10), pp. 22–23;
--   * $\mathcal D_\sigma(\mathcal H)=\{\rho\in\mathcal D(\mathcal H):\operatorname{tr}_A[\rho]=\operatorname{tr}_A[\sigma],\ \operatorname{tr}_B[\rho]=\operatorname{tr}_B[\sigma]\}$ (2.26) and $\mathcal P_\sigma(\mathcal H)$, the same with $\mathcal P(\mathcal H)$ (2.27), p. 27;
--   * the **modified relative entropy of entanglement** $E_M(\sigma)=\min_{\rho\in\mathcal D_\sigma(\mathcal H)}S(\sigma\|\rho)$ (2.28) and $B_M(\sigma)=\min_{\rho\in\mathcal P_\sigma(\mathcal H)}S(\sigma\|\rho)$ (2.29);
--   * for a set-valued map $\sigma\mapsto\mathcal C_\sigma(\mathcal H)$, $E_G(\sigma)=\min_{\rho\in\mathcal C_\sigma(\mathcal H)}S(\sigma\|\rho)$ (2.41), p. 29;
--   * for $\mu\in[0,1]$, $E_\mu(\sigma)=\min_{\omega\in\mathcal D_\sigma(\mathcal H)}\min_{\rho\in\mathcal D_\sigma(\mathcal H)}S(\rho\|\mu\sigma+(1-\mu)\omega)$ (2.42), p. 29.
--
--   **Formalization Note** Every minimum is an infimum in `EReal` (equal to the book's minimum where that is attained; $+\infty$ over an empty set). The definitions are stated for any finite bipartite index types $a\times b$; the book's $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ is $a=b=\mathrm{Fin}\,N$.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eqs. (2.9)–(2.10), (2.26)–(2.29), (2.41)–(2.42), pp. 22–23, 27, 29

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic

/-!
# Relative entropies of entanglement `E_R`, `B_R`, `E_M`, `B_M`, `E_G`, `E_μ`

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §2.2.2 and §2.2.4.

`S(σ‖ρ) = tr[σ(log₂ σ − log₂ ρ)]` (Eq. (7.7), p. III, PDF 135) is the published
`WildeQIT.QMemory.qRelEntropy σ ρ`: base-2 logarithms, value in `EReal`, `+∞` when
`supp σ ⊄ supp ρ`. Every "min" of the book is written as an infimum in `EReal`; the infimum over
an empty set is `+∞`.
-/

namespace EisertEntQIT.ModifiedREE

open WildeQIT WildeQIT.QMemory

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Relative entropy of entanglement** (Eq. (2.9), p. 22, PDF 32):
`E_R(σ) = min_{ρ ∈ D(H)} S(σ‖ρ)`. -/
noncomputable def relEntEnt (σ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ ρ ∈ {ρ : Matrix (a × b) (a × b) ℂ | EisertEntQIT.Negativity.IsSeparable ρ}, qRelEntropy σ ρ

/-- **PPT relative entropy of entanglement** (Eq. (2.10), p. 23, PDF 33):
`B_R(σ) = min_{ρ ∈ P(H)} S(σ‖ρ)`. -/
noncomputable def relEntPPT (σ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ ρ ∈ {ρ : Matrix (a × b) (a × b) ℂ | IsPPT ρ}, qRelEntropy σ ρ

/-- `D_σ(H)` (Eq. (2.26), p. 27, PDF 37): the separable states locally identical to `σ`,
`tr_A[ρ] = tr_A[σ]` and `tr_B[ρ] = tr_B[σ]`. -/
def locSep (σ : Matrix (a × b) (a × b) ℂ) : Set (Matrix (a × b) (a × b) ℂ) :=
  {ρ | EisertEntQIT.Negativity.IsSeparable ρ ∧ trA ρ = trA σ ∧ trB ρ = trB σ}

/-- `P_σ(H)` (Eq. (2.27), p. 27, PDF 37): the PPT states locally identical to `σ`. -/
def locPPT (σ : Matrix (a × b) (a × b) ℂ) : Set (Matrix (a × b) (a × b) ℂ) :=
  {ρ | IsPPT ρ ∧ trA ρ = trA σ ∧ trB ρ = trB σ}

/-- **Modified relative entropy of entanglement** (Eq. (2.28), p. 27, PDF 37):
`E_M(σ) = min_{ρ ∈ D_σ(H)} S(σ‖ρ)`. -/
noncomputable def modRelEnt (σ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ ρ ∈ locSep σ, qRelEntropy σ ρ

/-- **Modified PPT relative entropy** (Eq. (2.29), p. 27, PDF 37):
`B_M(σ) = min_{ρ ∈ P_σ(H)} S(σ‖ρ)`. -/
noncomputable def modRelEntPPT (σ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ ρ ∈ locPPT σ, qRelEntropy σ ρ

/-- `E_G` for a set-valued map `Φ : σ ↦ C_σ(H)` (Eq. (2.41), p. 29, PDF 39):
`E_G(σ) = min_{ρ ∈ C_σ(H)} S(σ‖ρ)`. -/
noncomputable def relEntFamily (C : Matrix (a × b) (a × b) ℂ → Set (Matrix (a × b) (a × b) ℂ))
    (σ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ ρ ∈ C σ, qRelEntropy σ ρ

/-- `E_μ` (Eq. (2.42), p. 29, PDF 39), `μ ∈ [0, 1]`:
`E_μ(σ) = min_{ω ∈ D_σ(H)} min_{ρ ∈ D_σ(H)} S(ρ‖μσ + (1 − μ)ω)`. The state `σ` enters the
second argument. `E_1(σ) = min_{ρ ∈ D_σ(H)} S(ρ‖σ)` may be `+∞` (p. 33, PDF 43). -/
noncomputable def muRelEnt (μ : ℝ) (σ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ ω ∈ locSep σ, ⨅ ρ ∈ locSep σ, qRelEntropy ρ ((μ : ℂ) • σ + ((1 - μ : ℝ) : ℂ) • ω)

end EisertEntQIT.ModifiedREE


