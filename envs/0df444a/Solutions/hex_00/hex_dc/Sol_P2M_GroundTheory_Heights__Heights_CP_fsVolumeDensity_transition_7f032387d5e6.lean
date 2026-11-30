-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_transition_7f032387d5e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:02.575955+00:00
-- url     : https://prove2.me/submissions/fa1cd278-1616-4fc9-beb9-77a3ac774a56

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_f9.hex_af.Thm_P2M_GroundTheory_Heights__Heights_CP_det_chernCoeff_transition_6f7e24967c98
import Theorems.hex_8e.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_CP_det_fderiv_real_transition_32506a30bf9b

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
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i j : Fin (N + 1)) {z : Fin N → ℂ}
    (hz : chartVec i z j ≠ 0) :
    fsVolumeDensity i z =
      |(fderiv ℝ (transition i j) z).det| * fsVolumeDensity j (transition i j z) := by
  rw [det_fderiv_real_transition i j hz, abs_of_nonneg (Complex.normSq_nonneg _), fsVolumeDensity,
    fsVolumeDensity, det_chernCoeff_transition i j hz, Complex.re_ofReal_mul]
  ring
end GroundTheory.Heights₂.Heights.CP
