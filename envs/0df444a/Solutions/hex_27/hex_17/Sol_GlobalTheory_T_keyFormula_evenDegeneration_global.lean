-- Prove2me | solution 1 for GlobalTheory.T.keyFormula_evenDegeneration_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T15:06:58.716756+00:00
-- url     : https://prove2.me/submissions/5dae3d6e-fd68-4f91-8f87-4db21de737ef

import Mathlib
import Definitions.hex_b6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobal
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_62.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobalStatement
import Theorems.hex_03.hex_36.Thm_GlobalTheory_KeyEvenClosing_keyGlob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : KeyGlob := by
  first | exact @GlobalTheory.KeyEvenClosing.keyGlob | exact GlobalTheory.KeyEvenClosing.keyGlob | (intros; apply GlobalTheory.KeyEvenClosing.keyGlob <;> assumption)
end _root_.GlobalTheory.T
