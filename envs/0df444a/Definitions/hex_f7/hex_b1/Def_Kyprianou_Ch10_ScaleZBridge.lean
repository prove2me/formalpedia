-- Prove2me | Definitions.hex_f7.hex_b1.Def_Kyprianou_Ch10_ScaleZBridge
-- name    : Kyprianou_Ch10_ScaleZBridge
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-08T03:27:48.92884+00:00
-- url     : https://prove2.me/theorems/f7b1fcb5-471f-5565-9479-c3552b1f1c4f
-- title:
--   Bridge between the Chapter 9 and Chapter 10 scale functions Z^(q)
-- statement:
--   Let $W : \mathbb{R}_{\ge 0} \to \mathbb{R}$ be a Chapter 10 scale function and $q \ge 0$. Extend $W$ to the whole real line by zero on negative arguments ($W_{\mathrm{ext}}(y) = W(y)$ for $y \ge 0$, $0$ otherwise, the textbook extension $W^{(q)}(x) = 0$ for $x < 0$). Then the Chapter 10 companion $Z^{(q)}(x) = 1 + q\int_{[0,x]} W$ equals the Chapter 9 companion $Z^{(q)}(x) = 1 + q\int_0^{\max(x,0)} W_{\mathrm{ext}}$, because $x \ge 0$ and the two integrands agree on $[0,x]$. This identifies the two chapters' $Z^{(q)}$ functions, so regularity and lower bounds proved for the Chapter 9 scale function (donor sourceRussianScaleZBasicV1) transport to Chapter 10.
-- source:
--   Kyprianou (2006), Chapter 9 scale function (Def_Kyprianou_Ch09_SourceCore) and Chapter 10 scale function (Def_Kyprianou_Ch10_Core02, StageD.scaleZ); bridge constructed in Prove2Me Round 21, Lane 5.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch10.Round21.Lane5

/-- Extend a Chapter 10 scale function `W : Time → ℝ` (domain `Time = ℝ≥0`) to a
    Chapter 9 scale function on the whole real line, by zero on negative arguments.
    This is the textbook extension: `W^(q)(x) = 0` for `x < 0`. -/
noncomputable def extendScaleW (W : Kyprianou.Ch10.Time → ℝ) : ℝ → ℝ :=
  fun y => if h : 0 ≤ y then W ⟨y, h⟩ else 0

/-- The Chapter 10 `Z^(q)` is the Chapter 9 `Z^(q)` of the extended scale function:
    the Chapter 10 set integral over `Icc 0 x` is the Chapter 9 interval integral
    over `(0)..(max x 0)`, since `x ≥ 0` and the two integrands agree on `[0, x]`. -/
theorem scaleZ_bridge (q : Kyprianou.Ch10.Time) (W : Kyprianou.Ch10.Time → ℝ)
    (x : Kyprianou.Ch10.Time) :
    Kyprianou.Ch10.StageD.scaleZ q W x =
      Kyprianou.Ch09.B1.scaleZ (q : ℝ) (extendScaleW W) (x : ℝ) := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := x.2
  unfold Kyprianou.Ch10.StageD.scaleZ Kyprianou.Ch09.B1.scaleZ
  rw [max_eq_left hx, intervalIntegral.integral_of_le hx,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hInt : (∫ s in Set.Icc (0 : ℝ) (x : ℝ), W (Real.toNNReal s) ∂ (volume : Measure ℝ)) =
      ∫ y in Set.Icc (0 : ℝ) (x : ℝ), extendScaleW W y ∂ (volume : Measure ℝ) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs.1
    show W (Real.toNNReal s) = extendScaleW W s
    have h2 : extendScaleW W s = W ⟨s, hs0⟩ := dif_pos hs0
    have hnn : Real.toNNReal s = ⟨s, hs0⟩ := NNReal.eq (Real.coe_toNNReal s hs0)
    rw [h2, hnn]
  rw [hInt]

end Kyprianou.Ch10.Round21.Lane5


