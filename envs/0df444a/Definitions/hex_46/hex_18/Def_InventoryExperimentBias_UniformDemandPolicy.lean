-- Prove2me | Definitions.hex_46.hex_18.Def_InventoryExperimentBias_UniformDemandPolicy
-- name    : InventoryExperimentBias_UniformDemandPolicy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:01:17.212422+00:00
-- url     : https://prove2.me/theorems/46189ee6-3224-56b1-808b-6250e656180b
-- title:
--   Equation (3) — uniform-demand predictive policy
-- statement:
--   True and estimated demand use the same positive uniform range. The predictive affine target uses the common capacity multiplier and all current item assignments; the implemented order-up-to level is the maximum of opening inventory and that target, with feasibility and complementary slackness.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Equation (3), p. 6

import Definitions.hex_07.hex_4b.Def_InventoryExperimentBias_MyopicProblem

open MeasureTheory
open scoped BigOperators

namespace InventoryExperimentBias

universe u

/-- True uniform-demand parameters and assignment-indexed forecast means. The range is common to
the true and estimated laws, exactly as in the paper's theoretical analysis. -/
structure UniformDemandPolicyData {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] (R : InventoryRun M Omega) where
  trueMean : Fin N → Fin T → ℝ
  range : Fin N → Fin T → ℝ
  range_pos : ∀ n t, 0 < range n t
  trueDemandLaw : ∀ n t, HasUniformLaw R.P (R.demand n t) (trueMean n t) (range n t)
  forecastMean : Assignment N T → Fin N → Fin T → ℝ
  multiplier : Assignment N T → Fin T → ℝ

/-- Mission-level name for the uniform-demand policy data of equation (3). -/
abbrev UniformDemandPolicy := @UniformDemandPolicyData

/-- The affine uniform-newsvendor target in equation (3). -/
noncomputable def affineTarget {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (D : UniformDemandPolicyData R)
    (W : Assignment N T) (n : Fin N) (t : Fin T) : ℝ :=
  D.forecastMean W n t + D.range n t *
    (2 * (M.margin n - D.multiplier W t) / M.totalMargin n - 1)

/-- Equation (3), including the inventory lower bound, shared-capacity KKT conditions and
the strict margin regime in which its affine expression is valid. -/
structure IsUniformDemandPolicy {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (D : UniformDemandPolicyData R) : Prop where
  multiplier_nonneg : ∀ W t, 0 ≤ D.multiplier W t
  multiplier_margin : ∀ W t n, D.multiplier W t < M.margin n
  orderUpTo_eq : ∀ W n t omega,
    R.orderUpTo W n t omega = max (R.inventory W n t.val omega) (affineTarget D W n t)
  capacity : ∀ W t omega, (∑ n, R.orderUpTo W n t omega) ≤ M.capacity
  complementary_slackness : ∀ W t omega,
    D.multiplier W t * (M.capacity - ∑ n, R.orderUpTo W n t omega) = 0

end InventoryExperimentBias


