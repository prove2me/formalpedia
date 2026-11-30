-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.starC_starC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:44:48.729656+00:00
-- url     : https://prove2.me/submissions/dd7034b9-a6dd-4a3b-931e-d11406e53eb2

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_UPel_HT_Datum_adjE_adjE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (g : D.endO) : (D.starC (D.starC g).unop).unop = g := Subtype.ext (D.adjE_adjE g)
end Datum
end GlobalTheory.UPel.HT
