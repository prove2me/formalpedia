-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.tTi_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:47:44.065346+00:00
-- url     : https://prove2.me/submissions/61efa2a3-3130-4130-b525-58c4a7d4224c

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Theorems.hex_8e.hex_d2.Thm_Formalism_MainNotions_S_Pv_Frames_conj_eq_self
import Theorems.hex_60.hex_ac.Thm_Formalism_MainNotions_S_Pv_Frames_Hpk_ne_dT
import Theorems.hex_b8.hex_c1.Thm_Formalism_MainNotions_S_Pv_Frames_conjT_tTi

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
theorem _root_.solution (k r : ℕ) : tTi k r ∈ UH (Hpk k r) := by
  show (tTi k r)ᴴ * Hpk k r * tTi k r = Hpk k r
  rw [conjT_tTi]
  exact conj_eq_self (fun i j h => Hpk_ne_dT i j h)
end Formalism.MainNotions.S.Pv.Frames
