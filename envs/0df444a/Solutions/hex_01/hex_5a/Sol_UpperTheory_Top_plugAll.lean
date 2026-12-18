-- Prove2me | solution 1 for UpperTheory.Top.plugAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:19:41.860896+00:00
-- url     : https://prove2.me/submissions/c9f6923d-e179-4979-b58a-a83631695b1a

import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ShapeOf
import Definitions.hex_c5.hex_92.Def_Development_AutomorphicArithmetic_CharacterBoxes_ShapeWin
import Definitions.hex_1f.hex_c9.Def_Development_AutomorphicArithmetic_CharacterBoxes_SupplyChi
import Definitions.hex_eb.hex_bf.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imprimitive
import Definitions.hex_b7.hex_2e.Def_Development_AutomorphicArithmetic_CharacterBoxes_EveryCharacter
import Theorems.hex_0e.hex_bb.Thm_UpperTheory_Top_plugWin
import Theorems.hex_65.hex_a5.Thm_UpperTheory_Top_imprimitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc
namespace UpperTheory.Top
theorem _root_.solution (hG : GlobalTheory.GLq.Green) (hV : UpperTheory.Top.VWin)
    (h : Nonempty (Hyps (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DRS)) : UpperTheory.EveryCharacter :=
  UpperTheory.Top.imprimitive (UpperTheory.Top.plugWin hG hV h)
end UpperTheory.Top
