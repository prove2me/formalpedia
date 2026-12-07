-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.TInt.density_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:29.484037+00:00
-- url     : https://prove2.me/submissions/0db36049-2b70-47f7-8da4-ecef2b9e0ce3

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_1b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitPowDecayLe
import Theorems.hex_4c.hex_8d.Thm_GlobalTheory_CompanionTheory_MajC_radial_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.TInt
open Ad3.K Ad3.K.LC Ad3.K.LC.B GlobalTheory.CompanionTheory.TateC
namespace GlobalTheory.CompanionTheory.MajC.TInt
theorem _root_.solution (σ : ℝ) (hσ : σ < 1) (N : ℕ) (hN : 4 - 4 * σ ≤ N) (q : ℝ) (hq : 0 < q)
    (z : ℂ) (hz : z ≠ 0) :
    (‖z‖ ^ 2)⁻¹ * (‖z‖ ^ (2 * σ - 2) / (1 + ‖z⁻¹‖ * q) ^ N) ≤
      q ^ (2 * σ - 2) * kern (2 - 2 * σ) q z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb := radial_bound (2 - 2 * σ) q ‖z‖ N (by linarith) hq hr (by linarith)
  have e1 : ‖z‖ ^ (-(2 + (2 - 2 * σ))) = (‖z‖ ^ 2)⁻¹ * ‖z‖ ^ (2 * σ - 2) := by
    rw [show -(2 + (2 - 2 * σ)) = (-2 : ℝ) + (2 * σ - 2) by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_two]
  have e2 : ‖z⁻¹‖ * q = q / ‖z‖ := by
    rw [norm_inv]
    field_simp
  have e3 : -(2 - 2 * σ) = 2 * σ - 2 := by ring
  have hk : kern (2 - 2 * σ) q z =
      (‖z‖ ^ 2)⁻¹ * min ((‖z‖ / q) ^ (2 - 2 * σ)) ((q / ‖z‖) ^ (2 - 2 * σ)) := rfl
  rw [e1, e3] at hb
  rw [e2, hk, div_eq_mul_inv, ← mul_assoc]
  exact hb
end GlobalTheory.CompanionTheory.MajC.TInt
