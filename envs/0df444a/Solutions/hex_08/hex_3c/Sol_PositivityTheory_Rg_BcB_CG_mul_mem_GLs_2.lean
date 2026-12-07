-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CG.mul_mem_GLs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:36:45.656145+00:00
-- url     : https://prove2.me/submissions/94e2396c-1591-48b1-8a10-013fb5e55bec

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.BcB.CG
variable {n : ℕ}
theorem isUnit_det_unitary (u : Matrix.unitaryGroup (Fin n) ℂ) : IsUnit (u.1.det) :=
  Matrix.isUnit_det_of_left_inverse (Unitary.star_mul_self_of_mem u.2)
end PositivityTheory.Rg.BcB.CG
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ}
theorem solution {y : Mat n} (hy : y ∈ GLs n) (u₁ u₂ : Matrix.unitaryGroup (Fin n) ℂ) :
    u₁.1 * y * u₂.1 ∈ GLs n := by
  show (u₁.1 * y * u₂.1).det ≠ 0
  rw [Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero (isUnit_det_unitary u₁).ne_zero hy) (isUnit_det_unitary u₂).ne_zero
