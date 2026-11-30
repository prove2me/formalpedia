-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.entries_discrete_parameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:25:41.42854+00:00
-- url     : https://prove2.me/submissions/3b86c245-8396-4aa4-a2c9-62958bd2896b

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
variable {G}
variable (G)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution : entries G.parD0 = G.cloud ∪ G.lows := by
  rw [parD0, entries_union, entries_plus, entries, image_image]; rfl
end GlobalTheory.SignedHC.GridData
