-- Prove2me | Definitions.hex_ae.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CoordinateEqPartialSumDifference
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CoordinateEqPartialSumDifference
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:56:49.499546+00:00
-- url     : https://prove2.me/theorems/aed1bb77-ab43-41a6-afe3-8ea8126a1a9d
-- title:
--   Coordinate Eq Partial Sum Difference
-- statement:
--   Definitions and structural lemmas for Coordinate Eq Partial Sum Difference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CoordinateEqPartialSumDifference.lean

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def weightPowerSumFunctional (k : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ a ∈ univ.filter (fun a : Fin n => a.val < k), LinearMap.proj a
def weightHeightFunctional : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ c : Fin n, ((n : ℝ) - (c : ℕ)) • LinearMap.proj c
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


