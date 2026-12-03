-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.lift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:35:26.76415+00:00
-- url     : https://prove2.me/submissions/a0072af6-bf5b-417e-a349-ef115ba673bb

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
variable {G : Type*} [CommGroup G] (g : ∀ F : FiniteSubfield, IdeleClassGroup F.1 →* G)
  (compat : ∀ (F E : FiniteSubfield) (h : F ≤ E) (c : IdeleClassGroup F.1),
    g E (FiniteSubfield.ideleClassMap h c) = g F c)
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (F : FiniteSubfield) (c : IdeleClassGroup F.1) : lift g compat (of F c) = g F c :=
  rfl
end GroundTheory.Global.IdeleClassLimit
