-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.TB.const_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:33:32.998934+00:00
-- url     : https://prove2.me/submissions/18347fd0-7fd9-4bf3-ab0e-6cf53d979ae3

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_5c.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.TB
namespace GlobalTheory.CompanionTheory.MajC.TB
theorem _root_.solution {ε A D E : ℝ} (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) :
    (D ^ 2 * E ^ 2)⁻¹ * (D * E ^ 2 / A) ^ ε = A ^ (-ε) * D ^ (-2 + ε) * E ^ (-2 + 2 * ε) := by
  rw [Real.rpow_add hD, Real.rpow_add hE, Real.rpow_neg hA.le, Real.rpow_neg hD.le,
    Real.rpow_neg hE.le, Real.rpow_two, Real.rpow_two, Real.div_rpow (by positivity) hA.le,
    Real.mul_rpow hD.le (by positivity), Real.rpow_mul hE.le, Real.rpow_two]
  have := (Real.rpow_pos_of_pos hA ε).ne'
  field_simp
end GlobalTheory.CompanionTheory.MajC.TB
