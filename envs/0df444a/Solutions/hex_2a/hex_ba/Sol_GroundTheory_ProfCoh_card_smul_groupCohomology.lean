-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_smul_groupCohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:07:12.826693+00:00
-- url     : https://prove2.me/submissions/0f279d87-70c5-4824-a8f7-59eeb13df6d2

import Mathlib
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Theorems.hex_46.hex_bb.Thm_GroundTheory_GroupCoh_card_smul_tateCohomology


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
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {Q : Type u} [Group Q] [Fintype Q] (M : Rep.{u} k Q) {n : ℕ}
    (hn : n ≠ 0) (x : groupCohomology M n) : Fintype.card Q • x = 0 := by
  have : NeZero n := ⟨hn⟩
  let e := (TateCohomology.isoGroupCohomology (R := k) (G := Q) n).app M
  obtain ⟨t, rfl⟩ : ∃ t, e.hom.hom t = x := ⟨e.inv.hom x, Iso.inv_hom_id_apply e x⟩
  have h := congrArg e.hom.hom (GroundTheory.GroupCoh.card_smul_tateCohomology M n t)
  rw [map_nsmul, map_zero] at h
  exact h
end GroundTheory.ProfCoh
