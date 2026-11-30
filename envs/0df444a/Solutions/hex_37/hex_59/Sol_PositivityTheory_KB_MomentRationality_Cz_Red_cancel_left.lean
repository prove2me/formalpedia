-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Red.cancel_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:09.977413+00:00
-- url     : https://prove2.me/submissions/454a0f34-7b4d-42dc-bdaa-e0e8d25c397e

import Mathlib
import Definitions.hex_5b.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_DdMemUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Red
namespace PositivityTheory.KB.MomentRationality.Cz.Red
theorem _root_.solution {N : ℕ} {A X B : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) {z c : ℂ} (hz : z ≠ 0)
    (h : (z • A) * X = c • (A * B)) : X = (z⁻¹ * c) • B := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have h2 : A * (z • X) = A * (c • B) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.smul_mul, h]
  have h3 : z • X = c • B := by
    have := congrArg (fun Y => A⁻¹ * Y) h2
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu] using this
  rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hz, one_smul]
end PositivityTheory.KB.MomentRationality.Cz.Red
