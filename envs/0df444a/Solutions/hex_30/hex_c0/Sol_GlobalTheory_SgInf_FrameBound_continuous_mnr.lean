-- Prove2me | solution 1 for GlobalTheory.SgInf.FrameBound.continuous_mnr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:35.357779+00:00
-- url     : https://prove2.me/submissions/ccffec57-5a74-48f5-bb38-df5eab957bf5

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Theorems.hex_27.hex_c4.Thm_GlobalTheory_LeadingMinorInv_zhat_eq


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
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (l : Fin (r + 1)) :
    Continuous fun γ : Mat k r => mnr (Zhat k r z z' γ) l := by
  unfold mnr
  refine Continuous.matrix_det (Continuous.matrix_submatrix ?_ _ _)
  rw [show Zhat k r z z' = fun γ => (flagMat k r z)ᴴ * (Hpk k r * (γ * flagMat k r z')) from
    funext (zhat_eq k r z z')]
  exact continuous_const.matrix_mul (continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const))
end GlobalTheory.SgInf.FrameBound
