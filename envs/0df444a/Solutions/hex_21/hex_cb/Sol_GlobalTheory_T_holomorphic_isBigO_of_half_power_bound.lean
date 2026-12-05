-- Prove2me | solution 1 for GlobalTheory.T.holomorphic_isBigO_of_half_power_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:54:21.765408+00:00
-- url     : https://prove2.me/submissions/554f0b25-a3df-4a3b-9360-9f26aeff2fe2

import Mathlib
import Definitions.hex_59.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBound
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBoundStatement
import Theorems.hex_81.hex_2f.Thm_GlobalTheory_isBigO_norm_pow_of_le_rpow_sub_half_euclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (n a : ℕ) (g : V n → ℂ) (ρ C : ℝ), 0 < n → 0 < ρ → DifferentiableOn ℂ g (Metric.ball 0 ρ) → (∀ z : V n, z ≠ 0 → ‖z‖ < ρ → ‖g z‖ ≤ C * ‖z‖ ^ ((a : ℝ) - 1 / 2)) → g =O[𝓝 0] fun z => ‖z‖ ^ a := by
  first | exact @GlobalTheory.isBigO_norm_pow_of_le_rpow_sub_half_euclidean | exact GlobalTheory.isBigO_norm_pow_of_le_rpow_sub_half_euclidean | (intros; apply GlobalTheory.isBigO_norm_pow_of_le_rpow_sub_half_euclidean <;> assumption)
