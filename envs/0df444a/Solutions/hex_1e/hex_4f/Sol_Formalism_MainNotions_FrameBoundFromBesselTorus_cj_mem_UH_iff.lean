-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.cj_mem_UH_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:49:43.494371+00:00
-- url     : https://prove2.me/submissions/340c8013-9f48-4b0f-b67d-967994dae4d7

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_9e.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousCjIT
import Theorems.hex_bd.hex_fb.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dM_mem_UH
import Theorems.hex_64.hex_af.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dMi_mem_UH
import Theorems.hex_fe.hex_d8.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_UH_mul
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (g : Mx k r) :
    cj k r κ τ g ∈ UH (Hpk k r) ↔ g ∈ UH (Hpk k r) := by
  constructor
  · intro h
    have := UH_mul (UH_mul (dM_mem_UH hκ hτ) h) (dMi_mem_UH hκ hτ)
    rwa [← cjI, cjI_cj hκ hτ] at this
  · intro h; exact UH_mul (UH_mul (dMi_mem_UH hκ hτ) h) (dM_mem_UH hκ hτ)
end Formalism.MainNotions.FrameBoundFromBesselTorus
