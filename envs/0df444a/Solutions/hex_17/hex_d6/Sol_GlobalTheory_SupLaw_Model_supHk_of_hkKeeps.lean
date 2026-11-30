-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.supHk_of_hkKeeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:19:45.784128+00:00
-- url     : https://prove2.me/submissions/e839f569-94a9-411a-ae3a-ef31d70fd741

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_77.hex_85.Thm_GlobalTheory_TwAll_Model_bsup_stable_of_hkKeeps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.SupLaw GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)
namespace GlobalTheory.SupLaw.Model
theorem _root_.solution (h : HkKeeps D.nth) : SupHk D := fun i hi j hj b k P hk f hf =>
  bsup_stable_of_hkKeeps D.nth h i hi j hj b k P hk ⟨f, hf, rfl⟩
end GlobalTheory.SupLaw.Model
