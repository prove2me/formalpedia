-- Prove2me | solution 1 for GlobalTheory.T.degenerationRecognition_of_abelianPartsIsoLabels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:18:32.886537+00:00
-- url     : https://prove2.me/submissions/65bc83d5-3e3c-45a1-a21e-a23cac9e9a80

import Mathlib
import Definitions.hex_11.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationRecognitionOfAbelianPartsIsoLabels
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationRecognitionOfAbelianPartsIsoLabelsStatement
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_Ex_Recognition_urec_of_abelian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UrCSt → URecSt := by
  first | exact @GlobalTheory.Ex.Recognition.urec_of_abelian | exact GlobalTheory.Ex.Recognition.urec_of_abelian | (intros; apply GlobalTheory.Ex.Recognition.urec_of_abelian <;> assumption)
end _root_.GlobalTheory.T
