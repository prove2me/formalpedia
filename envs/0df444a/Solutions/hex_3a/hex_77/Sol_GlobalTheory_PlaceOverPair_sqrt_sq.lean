-- Prove2me | solution 1 for GlobalTheory.PlaceOverPair.sqrt_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:21.452691+00:00
-- url     : https://prove2.me/submissions/b03ebc9d-ca76-4820-b6e5-3f69a782181a

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
open GlobalTheory GlobalTheory.PlaceOverPair
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.PlaceOverPair
theorem _root_.solution : H.sqrtMinusD ^ 2 = -(H.d : H.E) := H.sqd_sq
end GlobalTheory.PlaceOverPair
