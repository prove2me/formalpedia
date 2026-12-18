-- Prove2me | Definitions.hex_04.hex_ab.Def_PriorAgnosticIC_uniformWindow
-- name    : PriorAgnosticIC_uniformWindow
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:32.626642+00:00
-- url     : https://prove2.me/theorems/04abb238-59cd-5663-8e76-04e6eaad61ec
-- title:
--   $U_{s,L}$ — uniform temporal belief on the window $\{s,\dots,s+L-1\}$
-- statement:
--   $U_{s,L}$ is the uniform distribution over the rounds $\{s,s+1,\dots,s+L-1\}$ (rounds numbered $1,\dots,T$).
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Section 5, p. 19 (PDF 19)

import Mathlib

set_option autoImplicit false

namespace PriorAgnosticIC

/-- `U_{s,L}`: the **uniform temporal belief on the window** `{s, s+1, …, s+L−1}` of rounds,
numbered `1, …, T` as in the paper (the round `t : Fin T` is the paper's round `t + 1`).

arXiv:2602.20465v1, Section 5, p. 19 (PDF 19). -/
noncomputable def uniformWindow (T s L : ℕ) : Fin T → ℝ := fun t =>
  if s ≤ (t : ℕ) + 1 ∧ (t : ℕ) + 1 ≤ s + L - 1 then 1 / (L : ℝ) else 0

end PriorAgnosticIC


