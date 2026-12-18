-- Prove2me | Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
-- name    : PriorAgnosticIC_extRegret
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:19.61149+00:00
-- url     : https://prove2.me/theorems/ac1ed72f-a01c-5d4a-b8c1-212e30a03b2a
-- title:
--   Definitions 3.4-3.6 — weighted external, swap, pseudo- and pseudo swap-regret
-- statement:
--   For a temporal belief $\mathcal D$, rewards $u$ and recommendations $I$: $\mathrm{Reg}_{\mathcal D}=\max_{a}\sum_t \mathcal D(t)(u_{t,a}-u_{t,I_t})$, $\mathrm{SReg}_{\mathcal D}=\max_{\phi:A\to A}\sum_t \mathcal D(t)(u_{t,\phi(I_t)}-u_{t,I_t})$; $\mathrm{PReg}_{\mathcal D}$ and $\mathrm{PSReg}_{\mathcal D}$ are the same with the means $\mu_{t,\cdot}$ in place of $u_t$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Definitions 3.4-3.6, pp. 6-7 (PDF 6-7)

import Mathlib

set_option autoImplicit false

namespace PriorAgnosticIC

/-- **`D`-weighted realized external regret** (Definition 3.4) of the recommendations `I` against
the realized rewards `u`: `Reg_D = max_{a ∈ A} Σ_t D(t) (u_{t,a} − u_{t,I_t})`.

arXiv:2602.20465v1, Definition 3.4, p. 6 (PDF 6). -/
noncomputable def extRegret {A : Type*} [Fintype A] [Nonempty A] {T : ℕ} (D : Fin T → ℝ)
    (u : Fin T → A → ℝ) (I : Fin T → A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : A => ∑ t, D t * (u t a - u t (I t)))

/-- **`D`-weighted swap regret** (Definition 3.5):
`SReg_D = max_{ϕ : A → A} Σ_t D(t) (u_{t,ϕ(I_t)} − u_{t,I_t})`.

arXiv:2602.20465v1, Definition 3.5, p. 6 (PDF 6). -/
noncomputable def swapRegret {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (D : Fin T → ℝ) (u : Fin T → A → ℝ) (I : Fin T → A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ϕ : A → A => ∑ t, D t * (u t (ϕ (I t)) - u t (I t)))

/-- **`D`-weighted pseudo-regret** with respect to the mean sequence `μ` (Definition 3.6):
`PReg_D = max_{a ∈ A} Σ_t D(t) (μ_{t,a} − μ_{t,I_t})`.

arXiv:2602.20465v1, Definition 3.6, p. 7 (PDF 7). -/
noncomputable def pseudoRegret {A : Type*} [Fintype A] [Nonempty A] {T : ℕ} (D : Fin T → ℝ)
    (μ : Fin T → A → ℝ) (I : Fin T → A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : A => ∑ t, D t * (μ t a - μ t (I t)))

/-- **`D`-weighted pseudo swap-regret** with respect to `μ` (Definition 3.6):
`PSReg_D = max_{ϕ : A → A} Σ_t D(t) (μ_{t,ϕ(I_t)} − μ_{t,I_t})`.

arXiv:2602.20465v1, Definition 3.6, p. 7 (PDF 7). -/
noncomputable def pseudoSwapRegret {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (D : Fin T → ℝ) (μ : Fin T → A → ℝ) (I : Fin T → A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ϕ : A → A => ∑ t, D t * (μ t (ϕ (I t)) - μ t (I t)))

end PriorAgnosticIC


