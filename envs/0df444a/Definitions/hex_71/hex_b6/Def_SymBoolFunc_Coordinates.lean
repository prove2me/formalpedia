-- Prove2me | Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
-- name    : SymBoolFunc_Coordinates
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:20:00.045127+00:00
-- url     : https://prove2.me/theorems/71b64766-5a99-58ab-a2dd-3dab0b71ea24
-- title:
--   Logarithmic coordinate $\zeta=\log(-\lambda)$, drift $|\rho|$, angle $|\theta|$ and defect angle $\alpha_t$
-- statement:
--   Section 3.5 writes a nonzero complex number as $\lambda=-e^{\zeta}$ with $\zeta=\rho+i\theta$, $|\theta|\le\pi$.
--
--   - **`rootZeta λ`** $=\zeta=\log(-\lambda)$ (principal branch, $\operatorname{Im}\zeta\in(-\pi,\pi]$).
--   - **`rootDrift λ`** $=|\rho|=\bigl|\log|\lambda|\bigr|$, the *drift* of $\lambda$.
--   - **`rootAngle λ`** $=|\theta|=|\arg(-\lambda)|$, the *angle* of $\lambda$, its angular distance from $-1$.
--   - **`defectAngle n t`**: Definition 3.5, the *defect angle*
--   $$\alpha_t=2\arccos\Bigl(\tfrac12\binom nt^{1/n}\Bigr),\qquad\text{i.e.}\qquad (2\cos(\alpha_t/2))^n=\binom nt,\quad \alpha_t\in(0,\pi)\ \ (0\le t<n/2).$$
--
--   The binomial weight of a root on the unit circle is $|1-\lambda|^n=(2\cos(\theta/2))^n$, and the weight of the defect index $t$ is $\binom nt$. So roots of angle below $\alpha_t$ outweigh the defect and must be cancelled exactly by the test; roots of larger angle are handled by contour estimates (Sections 7–9). Drift measures distance from the unit circle and governs the rational filter of Section 6.
--
--   **Formalization Note.** `defectAngle` is defined by the closed formula for all $n,t$; the defining identity of Definition 3.5 is a separate lemma, valid for $0\le t<n/2$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.5 (angle and drift, eq. (3.9)) and Definition 3.5 (defect angle). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Coordinates.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights

namespace SymBoolFunc

open Complex
open scoped Real

/-- The logarithmic coordinate `ζ = log(-λ)`, with imaginary part in `(-π, π]`. -/
noncomputable def rootZeta (lam : ℂ) : ℂ := Complex.log (-lam)

/-- The drift `|ρ| = |log |λ||` of a complex number. -/
noncomputable def rootDrift (lam : ℂ) : ℝ := |Real.log ‖lam‖|

/-- The angle `|θ|` of a complex number: its angular distance from `-1`. -/
noncomputable def rootAngle (lam : ℂ) : ℝ := |Complex.arg (-lam)|

/-- Definition `def:defect-angle`: `α_t ∈ (0, π)` with `(2 cos(α_t/2))^n = C(n,t)`. -/
noncomputable def defectAngle (n t : ℕ) : ℝ :=
  2 * Real.arccos ((n.choose t : ℝ) ^ (1 / (n : ℝ)) / 2)

end SymBoolFunc


