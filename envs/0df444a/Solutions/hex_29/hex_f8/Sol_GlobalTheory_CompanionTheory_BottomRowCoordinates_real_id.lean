-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BottomRowCoordinates.real_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:05:06.02157+00:00
-- url     : https://prove2.me/submissions/be8970d5-6001-434c-840a-2748d5e08439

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
theorem solution {u w σ : ℝ} (hu : 0 < u) (hw : 0 < w) :
    (u * w ^ 2) ^ σ * u⁻¹ = u ^ (σ - 1) * w ^ (2 * σ) := by
  rw [Real.mul_rpow hu.le (sq_nonneg w), ← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le,
    mul_right_comm, ← Real.rpow_neg_one u, ← Real.rpow_add hu, sub_eq_add_neg]
  norm_cast
