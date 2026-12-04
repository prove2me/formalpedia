-- Prove2me | Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison
-- name    : PiBaseB_ResearchRestrictedComparison
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:12:23.687184+00:00
-- url     : https://prove2.me/theorems/f3fc49c2-9ffb-592b-b774-720de13172f0
-- title:
--   Upper and lower determinant estimates at a fixed base
-- statement:
--   For each admissible fixed-base data set, these definitions express an analytic upper bound and an arithmetic lower bound for the logarithm of a selected determinant. Both bounds use the same row count, height and mean weight.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedComparison.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters

/-! Terminal implications for power-denominator approximations, with the analytic,
interpolation, and improved arithmetic inputs stated separately. -/

open Filter
open scoped Topology
open OAI OAI.PiExponent PiNormality.RestrictedParameters

namespace PiNormality.RestrictedComparison

theorem finiteDenominators_two_le {b : ℕ} {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    2 ≤ finiteDenominators d i := (d.approximations i.val).1

theorem logWeights_eq {b : ℕ} {nu : ℝ} (d : FixedData b nu) (i : Fin d.m) :
    MatrixArithmetic.logWeights (finiteDenominators d) i = d.x (i.val + 1) :=
  (d.x_log i.val).symm

noncomputable def actualMinor {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ)
    (selection : Row d H → Column d H) : Matrix (Row d H) (Row d H) ℂ :=
  MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) (finiteDenominators d) selection

noncomputable def actualMean {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  MatrixArithmetic.meanRowWeight d.K d.v0 d.base.theta (finiteDenominators d) H

noncomputable def actualRowCount {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℕ :=
  Fintype.card (Row d H)

noncomputable def lowIndexCount {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℕ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights (finiteDenominators d))
    ((d.base.A : ℝ) * H)).card

noncomputable def collisionRate {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) : ℝ :=
  collisionConstant * d.base.eta ^ 2 * (actualRowCount d H : ℝ) /
    (H * (lowIndexCount d H : ℝ))

noncomputable def collisionLimit {b : ℕ} {nu : ℝ} (d : FixedData b nu) : ℝ :=
  collisionConstant *
    (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m))

def AnalyticAggregateStatement (b : ℕ) : Prop :=
  ∀ nu : ℝ, 1 < nu → ∀ d : FixedData b nu,
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ H : ℝ in atTop, ∀ selection : Row d H → Column d H,
        (actualMinor d H selection).det ≠ 0 →
        Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
          d.analyticError + error H +
            max (-collisionRate d H)
              (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H))

def ArithmeticAggregateStatement (b : ℕ) : Prop :=
  ∀ nu : ℝ, 1 < nu → ∀ d : FixedData b nu,
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ H : ℝ in atTop, ∀ selection : Row d H → Column d H,
        (actualMinor d H selection).det ≠ 0 →
          -(1 - (d.base.A : ℝ) * (1 - d.base.eta)) - d.arithmeticError - error H ≤
            Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H)

end PiNormality.RestrictedComparison


