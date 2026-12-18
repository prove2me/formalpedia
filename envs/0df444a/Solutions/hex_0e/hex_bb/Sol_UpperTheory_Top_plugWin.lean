-- Prove2me | solution 1 for UpperTheory.Top.plugWin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:48:27.070241+00:00
-- url     : https://prove2.me/submissions/3daf10f6-8026-4882-991a-6cf27c7a5007

import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ShapeOf
import Definitions.hex_c5.hex_92.Def_Development_AutomorphicArithmetic_CharacterBoxes_ShapeWin
import Definitions.hex_1f.hex_c9.Def_Development_AutomorphicArithmetic_CharacterBoxes_SupplyChi
import Definitions.hex_eb.hex_bf.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imprimitive
import Definitions.hex_b7.hex_2e.Def_Development_AutomorphicArithmetic_CharacterBoxes_EveryCharacter
import Theorems.hex_93.hex_d5.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_shape_of
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_b1.hex_6c.Thm_GlobalTheory_Fc_shape_of
import Theorems.hex_61.hex_89.Thm_UpperTheory_Top_shapeWin
import Theorems.hex_e8.hex_2d.Thm_UpperTheory_Top_supplyChi
import Theorems.hex_80.hex_87.Thm_UpperTheory_Top_zeroFreeAll_of_topG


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
    (h : Nonempty (Hyps (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DRS)) : Formalism.HC.ZeroFreeAll :=
  h.elim fun h => UpperTheory.Top.zeroFreeAll_of_topG (la := 3 / 2) (by norm_num)
    (GlobalTheory.Fc.shape_of _ _ _ _ (UpperTheory.Top.shapeWin hG) trivial trivial h) fun ψ => UpperTheory.Top.supplyChi ψ (hV ψ)
end UpperTheory.Top
