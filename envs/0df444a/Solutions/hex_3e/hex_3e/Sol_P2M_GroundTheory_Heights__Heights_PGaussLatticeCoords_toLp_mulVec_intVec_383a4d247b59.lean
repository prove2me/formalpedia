-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PGaussLatticeCoords_toLp_mulVec_intVec_383a4d247b59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T04:45:43.075805+00:00
-- url     : https://prove2.me/submissions/5da0328c-ce65-448f-8194-2ba050f61172

import Mathlib
import Definitions.hex_ff.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGauss
import Definitions.hex_bc.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGaussLatticeCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
open GroundTheory.Heights₂.Heights.PGaussLatticeCoords
namespace GroundTheory.Heights₂.Heights.PGaussLatticeCoords
theorem _root_.solution {g : ℕ} (B : Matrix (Fin g) (Fin g) ℝ) (k : Fin g → ℤ) :
    WithLp.toLp 2 (B *ᵥ intVec k) = ∑ i, k i • WithLp.toLp 2 (B *ᵥ Pi.single i 1) := by
  have h : intVec k = ∑ i, (k i : ℝ) • (Pi.single i 1 : Fin g → ℝ) := by
    ext j
    simp [intVec, Finset.sum_apply, Pi.single_apply]
  rw [h, Matrix.mulVec_sum, WithLp.toLp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, WithLp.toLp_smul, Int.cast_smul_eq_zsmul]
end GroundTheory.Heights₂.Heights.PGaussLatticeCoords
