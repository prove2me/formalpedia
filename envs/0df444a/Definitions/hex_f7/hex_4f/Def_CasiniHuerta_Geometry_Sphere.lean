-- Prove2me | Definitions.hex_f7.hex_4f.Def_CasiniHuerta_Geometry_Sphere
-- name    : CasiniHuerta_Geometry_Sphere
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:31:18.526875+00:00
-- url     : https://prove2.me/theorems/f74f86ba-a28a-40cf-a149-146908080065
-- title:
--   Sphere volumes $V(S^n)$, the constant $\gamma$ and the sphere–annulus integral of Eq. (39)
-- statement:
--   1. The volume of the unit $n$-sphere is
--   $$V(S^n) = \frac{(n+1)\,\pi^{(n+1)/2}}{\Gamma\big((n+3)/2\big)},$$
--   so $V(S^0) = 2$, $V(S^1) = 2\pi$, $V(S^2) = 4\pi$.
--   2. $\gamma = C_D\,V(S^{D-2})\,V(S^{D-3})$ with $C_D = C(0)/(2(D-1)(D-2))$.
--   3. For $x\in(0,1)$, the one-dimensional form of the sphere–annulus mutual information (39) is
--   $$I_{\rm sph}(x) = C_D\,x^{D-2}\,V(S^{D-2})\,V(S^{D-3})\int_0^\pi d\theta\,\frac{\cos\theta\,\sin^{D-3}\theta}{\big((1+x^2) - 2x\cos\theta\big)^{D-2}}.$$
--
--   **Formalization Note** The function is meaningful for $D\ge3$ and $0<x<1$, where the denominator is at least $(1-x)^{2(D-2)}>0$.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 9 (PDF 9), definition of V(S^n) below Eq. (37), Eq. (39), and the definition of γ below Eq. (40)

import Mathlib
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction

namespace CasiniHuerta.Geometry

/-- The volume of the unit `n`-sphere, arXiv:0812.1773v2, below Eq. (37), p. 9 (PDF 9):
`V(S^n) = (n + 1) π^{(n+1)/2} / Γ((n + 3)/2)` (`V(S⁰) = 2`, `V(S¹) = 2π`, `V(S²) = 4π`). -/
noncomputable def sphereVolume (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 3) / 2)

/-- `γ = C_D V(S^{D-2}) V(S^{D-3})`, arXiv:0812.1773v2, below Eq. (40), p. 9, with
`C_D = c / (2(D-1)(D-2))` and `c = C(0)`. -/
noncomputable def gammaConst (D : ℕ) (c : ℝ) : ℝ :=
  Current.conformalConst D c * sphereVolume (D - 2) * sphereVolume (D - 3)

/-- The one-dimensional form of the sphere–annulus mutual information, arXiv:0812.1773v2,
Eq. (39), second line, p. 9: for `x = R_A / R_B`,
`I_sph(x) = C_D x^{D-2} V(S^{D-2}) V(S^{D-3}) ∫_0^π cos θ sin^{D-3} θ / ((1 + x²) - 2x cos θ)^{D-2} dθ`.
Meaningful for `D ≥ 3` and `0 < x < 1` (the denominator is then at least `(1 - x)^{2(D-2)} > 0`). -/
noncomputable def sphereMI (D : ℕ) (c x : ℝ) : ℝ :=
  Current.conformalConst D c * x ^ (D - 2) * sphereVolume (D - 2) * sphereVolume (D - 3) *
    ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos θ * Real.sin θ ^ (D - 3) / ((1 + x ^ 2) - 2 * x * Real.cos θ) ^ (D - 2)

end CasiniHuerta.Geometry


