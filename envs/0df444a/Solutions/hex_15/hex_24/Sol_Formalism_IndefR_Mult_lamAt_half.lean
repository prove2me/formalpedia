-- Prove2me | solution 1 for Formalism.IndefR.Mult.lamAt_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:00:17.91462+00:00
-- url     : https://prove2.me/submissions/a5e2b227-2ba1-4572-869a-ee113fc4a1ad

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Theorems.hex_33.hex_99.Thm_Formalism_L2_NTheta_lamAt_int
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Mult
theorem _root_.solution {R : Ranks} (h : HCParam R) (a : Fin R.r) :
    ∃ z : ℤ, ((lamAt h a : ℚ) : ℝ) - ((R.r : ℝ) - 1) / 2 = z := by
  obtain ⟨z, hz⟩ := lamAt_int h a
  obtain ⟨s, hs⟩ := odd_r R
  refine ⟨z - s, ?_⟩
  rw [hz, hs]
  push_cast
  ring
end Formalism.IndefR.Mult
