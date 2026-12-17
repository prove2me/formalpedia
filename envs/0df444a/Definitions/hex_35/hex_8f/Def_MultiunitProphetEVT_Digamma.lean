-- Prove2me | Definitions.hex_35.hex_8f.Def_MultiunitProphetEVT_Digamma
-- name    : MultiunitProphetEVT_Digamma
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:35.214504+00:00
-- url     : https://prove2.me/theorems/358fa868-28d3-53f5-b9c4-c1d194275d14
-- title:
--   The digamma function $\psi=\Gamma'/\Gamma$
-- statement:
--   $\psi(r)=\Gamma'(r)/\Gamma(r)$ (Theorem 6.10, p. 16), with Mathlib's real Gamma function. It is used at $r=1,\dots,k$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 6.10, p. 16

import Mathlib

namespace MultiunitProphetEVT

/-!
# The digamma function (Theorem 6.10)

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Theorem 6.10, p. 16 (PDF 16): `ψ(r) := Γ'(r)/Γ(r)`.

**Formalization Note.** Defined literally as the paper writes it, with Mathlib's `Real.Gamma`
and `deriv`; it is used only at the positive integers `r = 1, …, k`, where `Γ` is positive and
differentiable.
-/

/-- The digamma function `ψ(r) = Γ'(r)/Γ(r)` (p. 16). -/
noncomputable def digamma (r : ℝ) : ℝ := deriv Real.Gamma r / Real.Gamma r

end MultiunitProphetEVT


