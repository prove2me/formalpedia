-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.conjI_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:09:29.702289+00:00
-- url     : https://prove2.me/submissions/7f6b0037-cceb-41aa-a3db-bd6e4e734bf2

import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Theorems.hex_e5.hex_d0.Thm_Formalism_MainNotions_S_Pv_Frames_tT_inv
import Theorems.hex_b2.hex_90.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution {k r : ℕ} (M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    tTi k r * M⁻¹ * tT k r = (tTi k r * M * tT k r)⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, tTi_inv, tT_inv, Matrix.mul_assoc]
end Formalism.MainNotions.S.Pv.Frames
