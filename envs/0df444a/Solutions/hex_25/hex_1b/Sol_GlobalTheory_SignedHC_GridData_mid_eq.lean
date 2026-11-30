-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.mid_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:05:31.854485+00:00
-- url     : https://prove2.me/submissions/e592a642-9b04-4f76-a1b3-5c740f6f99eb

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_a3.hex_43.Thm_GlobalTheory_SignedHC_GridData_a_pred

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
theorem _root_.solution {i : ℕ} (hi : 1 ≤ i) : G.mid i = G.a i + G.ga / 2 := by rw [mid, G.a_pred hi]; ring
end GlobalTheory.SignedHC.GridData
