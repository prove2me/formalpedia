-- Prove2me | Definitions.hex_6d.hex_5d.Def_Helfgott_Explicit
-- name    : Helfgott_Explicit
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T02:24:44.686797+00:00
-- url     : https://prove2.me/theorems/6d5d5fe1-76a5-5795-838f-ebb92022c3d4
-- title:
--   Explicit formula objects ($G_\delta$, good smoothing, $L'/L$ integrand)
-- statement:
--   显式公式所需的基础对象：旋转后的 Mellin 积分核 $J_r$、$D_r$、$P_r$ 及其沿 $\theta$ 参数化后的积分 $G_\delta(s)=\int_0^\infty J_r(s,\delta,0)\,dr$；好光滑函数类 `GoodSmoothing`（在 $3/2$ 处 Mellin 收敛、$\Re s>-1$ 上全纯、竖带上按 $K e^{-c|\Im s|}$ 衰减）；以及显式公式的被积函数 $hIntD$ 与 $\zeta$ 侧 $hZeta$。

import Mathlib
open Complex MeasureTheory Set Filter Asymptotics Metric
open scoped Real Topology Interval
namespace Helfgott

noncomputable def Jr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 1) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

noncomputable def Dr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) + 2 * π * I * δ * r * cexp (θ * I)))

noncomputable def Pr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 2) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

noncomputable def Gr (s : ℂ) (δ θ : ℝ) : ℂ := ∫ r in Set.Ioi (0:ℝ), Jr s δ θ r

structure GoodSmoothing (φ : ℝ → ℂ) (K c : ℝ) : Prop where
  continuousAt : ∀ y : ℝ, 0 < y → ContinuousAt φ y
  conv : MellinConvergent φ ((3 / 2 : ℝ) : ℂ)
  diff : ∀ s : ℂ, -1 < s.re → DifferentiableAt ℂ (mellin φ) s
  c_pos : 0 < c
  strip : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖mellin φ s‖ ≤ K * Real.exp (-(c * |s.im|))

noncomputable def hIntD (f : ℂ → ℂ) (φ : ℝ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  logDeriv f s * (mellin φ s * (x : ℂ) ^ s)

noncomputable def hZeta (φ : ℝ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  logDeriv riemannZeta s * (mellin φ s * (x : ℂ) ^ s)

end Helfgott


