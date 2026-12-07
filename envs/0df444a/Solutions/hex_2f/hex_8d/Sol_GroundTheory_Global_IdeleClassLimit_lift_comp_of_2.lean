-- Prove2me | solution 2 for GroundTheory.Global.IdeleClassLimit.lift_comp_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:46:38.259739+00:00
-- url     : https://prove2.me/submissions/22b4c34b-dc2a-4ad5-b065-2d8ae7bef45b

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
theorem solution (F : FiniteSubfield) : (lift g compat).comp (of F) = g F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
