-- Prove2me | solution 1 for GroundTheory.ProfCoh.infiniteEmbedAboveRep_comp_infiniteProjAboveRep_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:16.996054+00:00
-- url     : https://prove2.me/submissions/08a92807-11d9-4ef9-b5a9-42f7e03852fc

import Mathlib
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_c4.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Finite
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Theorems.hex_f1.hex_4e.Thm_GroundTheory_Global_IdeleGroup_infiniteProjAbove_infiniteEmbedAbove_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
open scoped NumberField.LiesOver
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : InfinitePlace K)
namespace GroundTheory.ProfCoh
theorem _root_.solution {v v' : InfinitePlace K}
    (h : v' ≠ v) : infiniteEmbedAboveRep (L := L) v ≫ infiniteProjAboveRep (L := L) v' = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  funext w
  change Additive.ofMul (infiniteProjAbove v' (infiniteEmbedAbove v fun w => (y w).toMul) w) = 0
  rw [infiniteProjAbove_infiniteEmbedAbove_of_ne h]
  rfl
end GroundTheory.ProfCoh
