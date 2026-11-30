-- Prove2me | solution 1 for GroundTheory.Global.Cyclotomic.fixedField_ker_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:18:18.879295+00:00
-- url     : https://prove2.me/submissions/986b9600-db7b-4144-ac07-f37e8f18be39

import Mathlib
import Definitions.hex_e8.hex_d0.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ProfiniteInteger
import Definitions.hex_58.hex_0b.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Frobenius
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
import Theorems.hex_af.hex_71.Thm_GroundTheory_Global_Cyclotomic_ker_character

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
open scoped Pointwise
open scoped GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
namespace GroundTheory.Global.Cyclotomic
theorem _root_.solution : fixedField character.ker = maxCyclotomic := by
  have : IsGalois ℚ ℚ̄ := IsAlgClosure.isGalois ℚ ℚ̄
  rw [ker_character, InfiniteGalois.fixedField_fixingSubgroup]
end GroundTheory.Global.Cyclotomic
