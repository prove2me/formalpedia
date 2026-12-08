-- Prove2me | Definitions.hex_83.hex_6a.Def_InteractionPictureSim_InteractionHam
-- name    : InteractionPictureSim_InteractionHam
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:22.407484+00:00
-- url     : https://prove2.me/theorems/836adcc7-9f0f-5b45-857a-64613e9998d4
-- title:
--   Interaction-picture Hamiltonian $H_I(s)=e^{iAs}Be^{-iAs}$
-- statement:
--   For time-independent $A,B\in\mathbb C^{N\times N}$ (the Hamiltonian $H=A+B$) and $s\in\mathbb R$, the interaction-picture Hamiltonian is $H_I(s)=e^{iAs}Be^{-iAs}$ (`interactionHam A B s`, matrix exponentials).
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, p. 7 (Section IV, Eq. (17))

import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace InteractionPictureSim

/-- The interaction-picture Hamiltonian of Section IV (p. 7, Eq. (17)): for a time-independent
`H = A + B`, `H_I(s) = e^{iAs} B e^{−iAs}` (matrix exponentials). -/
def interactionHam {N : ℕ} (A B : Mat N) (s : ℝ) : Mat N :=
  NormedSpace.exp ((Complex.I * (s : ℂ)) • A) * B * NormedSpace.exp ((-(Complex.I * (s : ℂ))) • A)

end InteractionPictureSim


