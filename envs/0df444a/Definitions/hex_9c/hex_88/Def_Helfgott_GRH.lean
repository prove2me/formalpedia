-- Prove2me | Definitions.hex_9c.hex_88.Def_Helfgott_GRH
-- name    : Helfgott_GRH
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T04:07:28.588241+00:00
-- url     : https://prove2.me/theorems/9c88f1ec-cc65-5ed6-ba2a-8e3ea32cebb1
-- title:
--   GRH up to height $T$
-- statement:
--   GRH 到高度 $T$：`GRHUpTo χ T` 表示 $L(s,\chi)$ 在 $0<\Re\rho<1$、$|\Im\rho|\le T$ 内的零点都满足 $\Re\rho=1/2$；以及 `GRHUpTo.mono`（高度下降仍成立）。Platt 的数值验证在平台上另以节点给出。

import Mathlib

open Real MeasureTheory FourierTransform

namespace TernaryGoldbach.MajorArcs

def GRHUpTo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Prop :=
  ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T → ρ.re = 1 / 2

theorem GRHUpTo.mono {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T T' : ℝ} (h : GRHUpTo χ T)
    (hT : T' ≤ T) : GRHUpTo χ T' :=
  fun ρ h0 h1 h2 h3 => h ρ h0 h1 h2 (h3.trans hT)

end TernaryGoldbach.MajorArcs


