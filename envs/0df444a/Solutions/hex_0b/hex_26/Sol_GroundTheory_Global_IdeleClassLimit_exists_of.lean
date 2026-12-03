-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.exists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:32.882519+00:00
-- url     : https://prove2.me/submissions/287a7db7-e5e7-46db-a68f-08dc67480d71

import Mathlib
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_a9.hex_3c.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassMapIdeleClassMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (z : IdeleClassLimit) : ∃ (F : FiniteSubfield) (c : IdeleClassGroup F.1),
    of F c = z := by
  obtain ⟨F, c, rfl⟩ := DirectLimit.exists_eq_mk
    (f := fun _ _ h ↦ FiniteSubfield.ideleClassMap h) z
  exact ⟨F, c, rfl⟩
end GroundTheory.Global.IdeleClassLimit
