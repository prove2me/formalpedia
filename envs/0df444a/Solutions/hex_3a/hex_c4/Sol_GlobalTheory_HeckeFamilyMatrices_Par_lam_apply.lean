-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.lam_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:43:25.872231+00:00
-- url     : https://prove2.me/submissions/e679f704-f6f6-43cf-a9e7-6c6b689a992d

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
theorem _root_.solution (w : ℕ) (x y : ℂ) (p : ℂ[X]) :
    lam w x y p = ∑ i ∈ Finset.range (w + 1), p.coeff i * (x ^ i * y ^ (w - i)) := by
  simp [lam, LinearMap.sum_apply, mul_comm]
end GlobalTheory.HeckeFamilyMatrices.Par
