-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BottomRowCoordinates.real_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:35:47.679103+00:00
-- url     : https://prove2.me/submissions/bcafa9e0-4a0e-4e23-a694-2ca62a9ddf79

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates
namespace GlobalTheory.CompanionTheory.BottomRowCoordinates
theorem _root_.solution {u w σ : ℝ} (hu : 0 < u) (hw : 0 < w) :
    (u * w ^ 2) ^ σ * u⁻¹ = u ^ (σ - 1) * w ^ (2 * σ) := by
  rw [Real.mul_rpow hu.le (by positivity), Real.rpow_sub_one hu.ne', div_eq_mul_inv]
  have : (w ^ 2) ^ σ = w ^ (2 * σ) := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le]; norm_num
  rw [this]; ring
end GlobalTheory.CompanionTheory.BottomRowCoordinates
