-- Prove2me | Definitions.hex_af.hex_38.Def_DiasRalphCVRepeater_Loss
-- name    : DiasRalphCVRepeater_Loss
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:57.886608+00:00
-- url     : https://prove2.me/theorems/af3881bb-3c21-583e-93a4-40447c97cf4e
-- title:
--   Lossy channel of transmission $\eta$: beam splitter with a vacuum environment, eq. (39)
-- statement:
--   The lossy channel of transmission $\eta$ is a beam splitter coupling mode $B$ to an environment mode $C$ in the vacuum (eq. (39)):
--   $$U_{BS}|n\rangle_B|0\rangle_C=\sum_{k=0}^n\sqrt{\binom nk}\,\eta^{k/2}(1-\eta)^{(n-k)/2}|k\rangle_B|n-k\rangle_C .$$
--   On $|v\rangle_B|0\rangle_C$ the output has coefficients $\langle b,c|U_{BS}|v,0\rangle=\sqrt{\binom{b+c}{b}}(\sqrt\eta)^b(\sqrt{1-\eta})^c\,v_{b+c}$. For a coherent input it gives $|\sqrt\eta z\rangle_B|\sqrt{1-\eta}z\rangle_C$; discarding $C$ leaves $|\sqrt\eta z\rangle$, eq. (1).
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, eq. (1), p. 2; eq. (39), p. 8

import Mathlib

/-!
# Lossy channel of transmission `η` as a beam splitter with a vacuum environment

Dias, Ralph, arXiv:1611.02794v1, eq. (1) (p. 2) and eq. (39) (p. 8):
`U_BS(|n⟩_B|0⟩_C) = ∑_{k=0}^n √(C(n,k)) η^{k/2} (1−η)^{(n−k)/2} |k⟩_B|n−k⟩_C`.

`lossBS η v b c = ⟨b|_B⟨c|_C U_BS (|v⟩_B ⊗ |0⟩_C)
  = √(C(b+c, b)) (√η)^b (√(1−η))^c v_{b+c}`.
-/

noncomputable section

namespace DiasRalphCVRepeater

/-- The two-mode output of the beam splitter of transmission `η` (39) on `|v⟩_B ⊗ |0⟩_C`:
coefficient of `|b⟩_B|c⟩_C`. -/
def lossBS (η : ℝ) (v : ℕ → ℂ) (b c : ℕ) : ℂ :=
  ((Real.sqrt (Nat.choose (b + c) b) * Real.sqrt η ^ b * Real.sqrt (1 - η) ^ c : ℝ) : ℂ) *
    v (b + c)

end DiasRalphCVRepeater


