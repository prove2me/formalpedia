-- Prove2me | Definitions.hex_d7.hex_e3.Def_Helfgott_FirstChoiceParams
-- name    : Helfgott_FirstChoiceParams
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T16:21:33.441914+00:00
-- url     : https://prove2.me/theorems/d7e39667-fbb4-5b59-b627-4d31cdb24909
-- title:
--   First-choice parameters [H, (6.49)]
-- statement:
--   Book §6.3.1 first-choice parameters, transcribed from calr3/ternary-goldbach `MinorArcs/FirstChoiceParams.lean`, `TypeIITotal.lean`, `TypeI.lean`, `InnerSums.lean`, `FirstChoice.lean`: the truncation parameter $\delta_0=\max(2,|\delta|/4)$; the curvature $C_{x,t}=\log\bigl(1+\log(4t)/(2\log(9T/(2.004t)))\bigr)$ with $T=x^{1/3}$; the Vaughan parameters $U=\lfloor T^2/(9\sqrt t)\rfloor$, $V=\lfloor 9T/2\rfloor$; $\zeta_3=1.27\,\zeta(3/2)^3$ and $\kappa_1=2/\pi^2+\zeta_3\sqrt{x/V}/U$; $\min(1,c/\delta^2)$; $c_0=31.521$; $c_2=6\pi/(5\sqrt{c_0})$; and the Fourier bound for $|(\log\cdot\eta_2)^{-\delta/2}|$.

import Mathlib

namespace Helfgott

/-- `δ₀ = max(2, |δ|/4)` [H, (6.49)]. -/
noncomputable def delta0 (δ : ℝ) : ℝ := max 2 (|δ| / 4)

/-- `C_{x,t} = log(1 + log(4t)/(2 log(9T/(2.004t))))` [H, (6.64)], with `T = x^{1/3}`. -/
noncomputable def Cxt (T t : ℝ) : ℝ :=
  Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))))

/-- `U = ⌊T²/(9√t)⌋` [H, (6.49)]. -/
noncomputable def U1 (T t : ℝ) : ℕ := ⌊T ^ 2 / (9 * √t)⌋₊

/-- `V = ⌊9T/2⌋` [H, (6.49)]. -/
noncomputable def V1 (T : ℝ) : ℕ := ⌊9 * T / 2⌋₊

/-- `ζ₃ = 1.27 · ζ(3/2)³` [H, (6.18)]. -/
noncomputable def zeta3 : ℝ := 1.27 * (riemannZeta (3 / 2)).re ^ 3

/-- `κ₁ = 2/Real.pi² + ζ₃·√(x/V)/U` [H, (6.18)]. -/
noncomputable def kap1 (x U V : ℝ) : ℝ := 2 / Real.pi ^ 2 + zeta3 * √(x / V) / U

/-- `min(1, c/δ²)` with the `δ = 0` convention. -/
noncomputable def minInv (c δ : ℝ) : ℝ := if δ = 0 then 1 else min 1 (c / δ ^ 2)

/-- `c₀ = 31.521` [H, (6.1)]. -/
noncomputable def c₀ : ℝ := 31.521

/-- `c₂ = 6Real.pi/(5√c₀)` [H, Lemma 4.2.2]. -/
noncomputable def c₂ : ℝ := 6 * Real.pi / (5 * √c₀)

/-- Fourier bound for `|(log·η₂)^{-δ/2}|` [H, (6.53)]. -/
noncomputable def logFourierBound (δ : ℝ) : ℝ :=
  if δ = 0 then 2 - Real.log 4 else min (2 - Real.log 4) (96 * Real.log 2 / (Real.pi * δ) ^ 2)

end Helfgott


