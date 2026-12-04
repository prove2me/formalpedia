-- Prove2me | solution 1 for P2M_UpperTheory_V_Loc_Tor__2_apply_f0bf80ffd6e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:19:45.510314+00:00
-- url     : https://prove2.me/submissions/64f67f70-2f8f-472c-be58-6121404d3542

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]
open UpperTheory.V.Loc.Tor
variable {η : G →* ℤˣ} (T : Tor η B)
namespace UpperTheory.V.Loc.Tor
theorem _root_.solution (g : G) : (T.χ2 g : B) = ((η g : ℤ) : B) * ((T.t g 0 / T.t g 2 : Bˣ) : B) := rfl
end UpperTheory.V.Loc.Tor
