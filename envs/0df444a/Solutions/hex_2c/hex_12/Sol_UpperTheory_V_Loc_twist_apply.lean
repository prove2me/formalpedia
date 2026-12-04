-- Prove2me | solution 1 for UpperTheory.V.Loc.twist_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:20:47.237323+00:00
-- url     : https://prove2.me/submissions/88245373-2dc9-4c70-a6eb-852b7b16e7e7

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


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
namespace UpperTheory.V.Loc
theorem _root_.solution {V : Type} [AddCommGroup V] [Module B V] (a : G →* Bˣ) (ρ : Representation B G V) (g : G)
    (v : V) : twist a ρ g v = (a g : B) • ρ g v := rfl
end UpperTheory.V.Loc
