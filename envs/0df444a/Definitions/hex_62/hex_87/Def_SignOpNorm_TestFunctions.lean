-- Prove2me | Definitions.hex_62.hex_87.Def_SignOpNorm_TestFunctions
-- name    : SignOpNorm_TestFunctions
-- status  : Definition
-- author  : @mathandai2026
-- created : 2026-12-07T12:09:20.821568+00:00
-- url     : https://prove2.me/theorems/62873eef-e259-5ded-a53a-e40778e5caec
-- title:
--   Test functions $g_n$, $\varphi_\varepsilon$, $f_\varepsilon$ for the sharpness arguments
-- statement:
--   Explicit functions used in the sharpness arguments of the mission, with $b_0,c_0$ the constants of the basic setting.
--
--   1. For $n\in\mathbb N$: $g_n(x)=\max\bigl(-1,\min(1,nx)\bigr)$.
--   2. For $\varepsilon>0$: $\varphi_\varepsilon(t)=b_0\max\bigl(0,\min\bigl(1,(c_0-|t|)/\varepsilon\bigr)\bigr)$ and
--   $$f_\varepsilon(x)=\int_0^x\varphi_\varepsilon(t)\,dt.$$
--
--   The functions $g_n$ and $f_\varepsilon$ witness sharpness of the bounds for $k=0$ and $k=1$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Subsection 1.4 (proof of Theorem 1, cases k=0 and k=1, part (L))

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic

/-!
# Test functions for the sharpness arguments

Source: proof of Theorem 1, cases `k = 0` (L) and `k = 1` (L).
-/

namespace SignOpNorm

/-- Case `k = 0`, (L): `g_n(x) = max(-1, min(1, n x))`. -/
noncomputable def gTest (n : ℕ) (x : ℝ) : ℝ :=
  max (-1) (min 1 ((n : ℝ) * x))

/-- Case `k = 1`, (L): `φ_ε(t) = b₀ · max(0, min(1, (c₀ - |t|)/ε))`. -/
noncomputable def phiEps (ε t : ℝ) : ℝ :=
  b0 * max 0 (min 1 ((c0 - |t|) / ε))

/-- Case `k = 1`, (L): `f_ε(x) = ∫_0^x φ_ε(t) dt`. -/
noncomputable def fEps (ε x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, phiEps ε t

end SignOpNorm


