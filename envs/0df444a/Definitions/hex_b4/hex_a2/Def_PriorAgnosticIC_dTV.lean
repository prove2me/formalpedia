-- Prove2me | Definitions.hex_b4.hex_a2.Def_PriorAgnosticIC_dTV
-- name    : PriorAgnosticIC_dTV
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:25.018355+00:00
-- url     : https://prove2.me/theorems/b4a2d9e7-096b-5535-9465-e7516f205230
-- title:
--   Total variation distance of temporal beliefs
-- statement:
--   $d_{TV}(\mathcal D_1,\mathcal D_2)=\tfrac12\sum_{t\in[T]}|\mathcal D_1(t)-\mathcal D_2(t)|$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma B.1, pp. 26-27 (PDF 26-27)

import Mathlib

set_option autoImplicit false

namespace PriorAgnosticIC

/-- **Total variation distance** of two temporal beliefs,
`d_TV(D₁, D₂) = ½ Σ_t |D₁(t) − D₂(t)|`.

arXiv:2602.20465v1, Lemma B.1, pp. 26-27 (PDF 26-27). -/
noncomputable def dTV {T : ℕ} (D₁ D₂ : Fin T → ℝ) : ℝ :=
  (1 / 2) * ∑ t : Fin T, |D₁ t - D₂ t|

end PriorAgnosticIC


