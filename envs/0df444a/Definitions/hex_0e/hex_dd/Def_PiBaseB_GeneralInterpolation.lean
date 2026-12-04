-- Prove2me | Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
-- name    : PiBaseB_GeneralInterpolation
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:41:43.015482+00:00
-- url     : https://prove2.me/theorems/0eddbce8-e453-552c-9097-98b46789dfed
-- title:
--   Fixed-base data and the global interpolation statement
-- statement:
--   For an integer base $b$ and an exponent $\nu>1$, fix admissible interpolation data with denominators drawn from the powers of $b$. The statement asserts that for every real height threshold $L$ there is some $H\ge L$ at which the corresponding interpolation matrix is surjective.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedComparison.lean#L79-L81

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045

open Filter
open scoped Topology BigOperators
open OAI OAI.PiExponent

namespace PiNormality.RestrictedParameters

structure Data (b : ℕ) (nu Lambda c : ℝ) where
  base : Parameters (nu + 1)
  epsilon : ℝ
  F0 : ℝ
  m : ℕ
  K : ℕ
  w0 : ℚ
  v0 : ℚ
  sigma : ℚ
  p : ℕ → ℤ
  q : ℕ → ℕ
  x : ℕ → ℝ
  wstar : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_lt_gap : epsilon <
    nu * ((base.A : ℝ) * (1 - base.eta) - base.theta) - (1 - (base.A : ℝ) * (1 - base.eta))
  epsilon_le_half : epsilon ≤ 1 / 2
  F0_pos : 0 < F0
  F0_large : 2 / (base.theta : ℝ) < F0
  initial_margin : nu / F0 < epsilon / 3
  m_pos : 1 ≤ m
  K_eq : K = dimensionK (base.C : ℝ) m
  K_pos : 1 ≤ K
  w0_eq : (w0 : ℝ) = dimensionW (base.B : ℝ) m
  v0_eq : (v0 : ℝ) = dimensionV (base.theta : ℝ) base.B base.C m
  w0_pos : 0 < (w0 : ℝ)
  v0_pos : 0 < (v0 : ℝ)
  volume_eq : (K : ℝ) * ((w0 : ℝ) / v0) * (base.theta : ℝ) ^ m = 1 / 2
  volume_lt_one : (K : ℝ) * (base.theta : ℝ) ^ m < 1
  dimension_margin :
    (Lambda * F0 * (m : ℝ) + 2 * Real.log 2) / (v0 : ℝ) +
      100 * (K : ℝ) / (w0 : ℝ) < epsilon / 3
  collision_margin : 2 < c *
    (base.eta ^ 2 * (K : ℝ) * (base.theta : ℝ) ^ m /
      (((m : ℝ) + 1) * (v0 : ℝ) * (base.A : ℝ) ^ m))
  sigma_pos : 0 < (sigma : ℝ)
  sigma_volume : (1 + 3 * (sigma : ℝ)) ^ (m + 1) *
    ((K : ℝ) * ((w0 : ℝ) / v0) * (base.theta : ℝ) ^ m) < 1
  sigma_centers : (1 + 3 * (sigma : ℝ)) ^ m *
    ((K : ℝ) * (base.theta : ℝ) ^ m) < 1
  sigma_theta : (1 + (sigma : ℝ)) * (base.theta : ℝ) < 1
  x_zero : x 0 = 1
  x_log : ∀ n, x (n + 1) = (Nat.ceil (Real.log (q n)) : ℝ)
  approximations : ∀ n, 2 ≤ q n ∧ p n ≠ 0 ∧
    |Real.pi - (p n : ℝ) / q n| ≤ (q n : ℝ) ^ (-nu)
  x_one_le : ∀ i, 1 ≤ x i
  weight_growth : PiExponentApprox.SeparatedWeightGrowth m
    (PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m sigma)
      w0 v0 base.theta) x
  wstar_pos : 0 < wstar
  wstar_lower : ∀ i : Fin m, wstar ≤ x (i.val + 1)
  wstar_attained : ∃ i : Fin m, wstar = x (i.val + 1)
  weight_margin : Lambda * (∑ i : Fin m, 1 / x (i.val + 1)) +
    weightErrorCoefficient nu 1 K / wstar < epsilon / 3

  q_power : ∀ i, ∃ e : ℕ, q i = b ^ e
  low_label_margin : 2 * ((m : ℝ) + 1) * (K : ℝ) * (base.A : ℝ) ^ m < base.eta / 2

end PiNormality.RestrictedParameters

open PiNormality.RestrictedParameters

namespace PiNormality.RestrictedComparison

noncomputable def collisionConstant : ℝ := Real.log 2 / 4

abbrev FixedData (b : ℕ) (nu : ℝ) := Data b nu Arithmetic.lcmConstant collisionConstant

noncomputable def finiteNumerators {b : ℕ} {nu : ℝ} (d : FixedData b nu) : Fin d.m → ℤ :=
  fun i => d.p i.val

noncomputable def finiteDenominators {b : ℕ} {nu : ℝ} (d : FixedData b nu) : Fin d.m → ℕ :=
  fun i => d.q i.val

abbrev Row {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  InterpolationMatrix.Row d.K d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H

abbrev Column {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :=
  InterpolationMatrix.Column d.w0 (MatrixArithmetic.logWeights (finiteDenominators d)) H

noncomputable def actualMatrix {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) :
    Matrix (Row d H) (Column d H) ℂ :=
  InterpolationMatrix.truncatedLogMatrix d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)

def GlobalInterpolationStatement (b : ℕ) : Prop :=
  ∀ nu : ℝ, 1 < nu → ∀ d : FixedData b nu,
    ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin

end PiNormality.RestrictedComparison


