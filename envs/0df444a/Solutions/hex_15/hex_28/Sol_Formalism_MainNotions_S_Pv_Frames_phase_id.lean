-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.phase_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:51:23.044955+00:00
-- url     : https://prove2.me/submissions/2ac4f693-2416-418b-92e2-2cf6954c5ca4

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt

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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (r a b : ℕ) (hb : b ≤ r) :
    Complex.I ^ b * star (Complex.I ^ a) * (-1 : ℂ) ^ (r - b) = (-1 : ℂ) ^ r * (-Complex.I) ^ (a + b) := by
  have hs : star (Complex.I ^ a) = (-Complex.I) ^ a := by
    rw [star_pow, Complex.star_def, Complex.conj_I]
  have hI : Complex.I ^ b = (-1 : ℂ) ^ b * (-Complex.I) ^ b := by
    rw [← mul_pow]; congr 1; ring
  have hr : (-1 : ℂ) ^ r = (-1 : ℂ) ^ b * (-1 : ℂ) ^ (r - b) := by
    rw [← pow_add]; congr 1; omega
  rw [hs, hI, hr, pow_add]
  ring
end Formalism.MainNotions.S.Pv.Frames
