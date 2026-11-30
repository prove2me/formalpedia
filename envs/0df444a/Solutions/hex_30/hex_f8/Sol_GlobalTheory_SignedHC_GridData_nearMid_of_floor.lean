-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.nearMid_of_floor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:33:10.354562+00:00
-- url     : https://prove2.me/submissions/2d12a86a-5042-4cbf-91fb-01417740673f

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution (h : ∀ i ∈ Icc 1 G.m, G.cen i = ⌊G.mid i⌋) : G.NearMid := by
  intro i hi
  have h1 := Int.floor_le (G.mid i)
  have h2 := Int.lt_floor_add_one (G.mid i)
  rw [h i hi, abs_le]; constructor <;> linarith
end GlobalTheory.SignedHC.GridData
