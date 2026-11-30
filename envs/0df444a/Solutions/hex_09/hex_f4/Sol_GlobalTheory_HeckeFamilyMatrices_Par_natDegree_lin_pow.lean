-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.natDegree_lin_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:45:31.942254+00:00
-- url     : https://prove2.me/submissions/45e388e6-d991-442c-bd24-f594f6ab7c8e

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par
namespace GlobalTheory.HeckeFamilyMatrices.Par
theorem _root_.solution (a b : ℂ) (i : ℕ) : ((C a * X + C b) ^ i).natDegree ≤ i := by
  refine natDegree_pow_le.trans ?_
  have : (C a * X + C b).natDegree ≤ 1 := natDegree_linear_le
  simpa using Nat.mul_le_mul_left i this
end GlobalTheory.HeckeFamilyMatrices.Par
