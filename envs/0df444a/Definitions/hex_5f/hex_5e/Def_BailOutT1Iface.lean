-- Prove2me | Definitions.hex_5f.hex_5e.Def_BailOutT1Iface
-- name    : BailOutT1Iface
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:17.775133+00:00
-- url     : https://prove2.me/theorems/5f5e1af0-bc46-5c59-b50e-e27263c374c2
-- title:
--   Grid sums and jump ratios for the double-barrier strategy
-- statement:
--   Auxiliary definitions for the Itô-free proof of Theorem 1 (expected discounted dividends and injections of the double-barrier strategy $\bar\pi_{0,a}$).
--
--   For a deterministic path triple $(X,L,R)$ and initial capital $x$, they define:
--
--   1. the reserve $V_t=x+X_t-L_{t+}+R_t$ and the grid $t_j=jT/n$;
--   2. the jump $\Delta R_u=R_u-R_{u-}$ of the injection process;
--   3. for a test function $g$, the jump ratio $(g(0)-g(-z))/z$, equal to $g'(0)$ when $z=0$;
--   4. the grid remainder sums and their pathwise limit $-g'(a)\int_{[0,T]}e^{-qu}dL_u+\int_{[0,T]}e^{-qu}\rho_g(\Delta R_u)\,dR_u$;
--   5. the two test functions $f_L=Z/(qW(a))$ and $f_R=-\bar Z-\psi'(0+)/q+Z(a)Z/(qW(a))$ of Theorem 1.
-- source:
--   Avram, Palmowski, Pistorius (2007), Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Sections 4-5 (Theorem 1, Proposition 4)

import Definitions.hex_4f.hex_55.Def_BailOutVFIface

/-!
# T1 interface: shared definitions for the Itô-free proof of Theorem 1
(expected discounted dividends / injections of the double-barrier strategy)

Only definitions live here (no theorems); module files `Solutions/T1_*.lean` import this file.

Notation for a deterministic path triple `(X, L, R)` (paths on `[0, ∞)`) and initial capital `x`:
`V_t = x + X_t - L_{t+} + R_t` (`Vpath`), the grid `t_j = j T / n` (`tg`), the jump
`ΔR_u = R_u - R_{u-}` (`jumpAt`), and for a test function `g` the jump ratio
`(g(0) - g(-z)) / z` (`= g'(0)` at `z = 0`, `jumpRatio`).
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

/-- the post-decision path `V_{t+} = x + X_t - L_{t+} + R_t` of deterministic paths
(for `X = Lv.X · ω`, `L = π.L · ω`, `R = π.R · ω` this is `controlledRight Lv x π t ω`) -/
noncomputable def Vpath (x : ℝ) (X L R : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  x + X t.toNNReal - Function.rightLim (pathExt L) t + R t.toNNReal

/-- grid time `t_j = j T / n` -/
noncomputable def tg (T : ℝ) (n j : ℕ) : ℝ := (j : ℝ) * T / n

/-- the discounted grid remainder sum
`∑_{j<n} e^{-q t_{j+1}} [g(V_{t_{j+1}}) - g(V_{t_j} + X_{t_{j+1}} - X_{t_j})]` -/
noncomputable def gridSum (q x T : ℝ) (X L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.exp (-q * tg T n (j + 1)) *
    (g (Vpath x X L R (tg T n (j + 1))) -
      g (Vpath x X L R (tg T n j) + (X (tg T n (j + 1)).toNNReal - X (tg T n j).toNNReal)))

/-- jump ratio `(g(0) - g(-z)) / z`, extended by `g'(0)` at `z = 0` -/
noncomputable def jumpRatio (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z = 0 then deriv g 0 else (g 0 - g (-z)) / z

/-- jump `R_u - R_{u-}` of the extended path at `u ∈ ℝ` -/
noncomputable def jumpAt (R : ℝ≥0 → ℝ) (u : ℝ) : ℝ :=
  pathExt R u - Function.leftLim (pathExt R) u

/-- the pathwise limit of the grid remainder sum:
`-g'(a) ∫_{[0,T]} e^{-qt} dL_t + ∫_{[0,T]} e^{-qu} ρ_g(ΔR_u) dR_u` with `ρ_g = jumpRatio g`
(continuous part of `R` weighted by `g'(0)`, a jump `z` of `R` contributes `g(0) - g(-z)`) -/
noncomputable def lamFun (q a T : ℝ) (L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) : ℝ :=
  -(deriv g a) * (discOn q L (Set.Icc 0 T)).toReal +
    ∫ u in Set.Icc 0 T, Real.exp (-q * u) * jumpRatio g (jumpAt R u) ∂(pathMeasure R)

/-- target functional `-c_L ∫_{[0,T]} e^{-qt} dL_t + c_R ∫_{[0,T]} e^{-qt} dR_t` -/
noncomputable def targetFun (q T cL cR : ℝ) (L R : ℝ≥0 → ℝ) : ℝ :=
  -cL * (discOn q L (Set.Icc 0 T)).toReal + cR * (discOn q R (Set.Icc 0 T)).toReal

/-- `f_L(y) = Z^{(q)}(y) / (q W^{(q)}(a))`, the right-hand side of (4.3) -/
noncomputable def fL (q : ℝ) (W : ℝ → ℝ) (a y : ℝ) : ℝ :=
  Zq q W y / (q * W a)

/-- `f_R(y) = -Z̄^{(q)}(y) - m/q + Z^{(q)}(a) Z^{(q)}(y) / (q W^{(q)}(a))` with `m = ψ'(0+)`,
the right-hand side of (4.4) -/
noncomputable def fR (q m : ℝ) (W : ℝ → ℝ) (a y : ℝ) : ℝ :=
  -Zbar q W y - m / q + Zq q W a / (q * W a) * Zq q W y

end AvramDividend.BailOut.T1


