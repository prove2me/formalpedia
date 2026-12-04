-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.bijective_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:39:24.580424+00:00
-- url     : https://prove2.me/submissions/b4b5d6c6-0b53-4386-bee5-97e3f4618e4f

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution {F G : X.Modules} (e : F ≅ G) (V : X.Opens) :
    Function.Bijective (e.hom.app V) := ConcreteCategory.bijective_of_isIso (e.hom.app V)
end GlobalTheory.AbLaw.LbSheafModel
