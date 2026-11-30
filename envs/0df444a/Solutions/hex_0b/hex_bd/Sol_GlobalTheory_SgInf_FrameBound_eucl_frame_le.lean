-- Prove2me | solution 1 for GlobalTheory.SgInf.FrameBound.eucl_frame_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:03.073612+00:00
-- url     : https://prove2.me/submissions/3bca2027-0b6e-41a2-b6a4-84a695b6413b

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Theorems.hex_aa.hex_84.Thm_GlobalTheory_SgInf_FrameBound_eucl_le_sum
import Theorems.hex_04.hex_7f.Thm_GlobalTheory_LeadingMinorInv_mul_flagMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.LeadingMinorInv
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FrameBound
variable {k r : ℕ}
namespace GlobalTheory.SgInf.FrameBound
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (s : Mat k r) (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (e : s * flagMat k r z = flagMat k r z * P) (a : ℝ) (hP : ∀ i j, ‖P i j‖ ≤ a) (b : Fin (r + 1)) :
    eucl (s *ᵥ fvec k r z b) ≤ (∑ i, ∑ c, ‖flagMat k r z i c‖) * a := by
  refine (eucl_le_sum _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_flagMat, e, mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hP c b) (norm_nonneg _)
end GlobalTheory.SgInf.FrameBound
