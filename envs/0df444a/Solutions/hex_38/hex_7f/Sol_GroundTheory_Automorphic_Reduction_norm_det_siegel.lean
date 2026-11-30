-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.norm_det_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:07.738982+00:00
-- url     : https://prove2.me/submissions/be7bf49b-600c-4b06-a441-7ce6fed5e1d8

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Theorems.hex_7b.hex_5d.Thm_GroundTheory_Automorphic_Reduction_norm_det_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {n : ℕ} {b : GL (Fin n) 𝕜}
    (hb : (b : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular) (r : PosDiag (Fin n))
    (k : unitaryGroup (Fin n) 𝕜) :
    ‖((b * diagPosOf r * Unitary.toUnits k : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).det‖ =
      ∏ i, (‖(b : Matrix (Fin n) (Fin n) 𝕜) i i‖ * r.1 i) := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul,
    det_of_isUpperTriangular hb, coe_diagPosOf, det_diagonal, Unitary.val_toUnits_apply,
    norm_det_unitary, mul_one, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RCLike.norm_ofReal, abs_of_pos (r.2 i)]
end GroundTheory.Automorphic.Reduction
