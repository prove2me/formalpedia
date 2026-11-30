-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.psi_conjI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:56:19.614239+00:00
-- url     : https://prove2.me/submissions/d5668fe8-02bb-4d1a-8d2b-f5bc807208d5

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Theorems.hex_e2.hex_d6.Thm_Formalism_MainNotions_S_Pv_Frames_ell_conjI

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
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {c c' : ℂ} (hc : c' * Complex.I = c)
    (M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    psi k r z c' (tTi k r * M * tT k r) = psi k r z c M := by
  unfold psi
  rw [ell_conjI hz, ← mul_assoc, hc]
end Formalism.MainNotions.S.Pv.Frames
