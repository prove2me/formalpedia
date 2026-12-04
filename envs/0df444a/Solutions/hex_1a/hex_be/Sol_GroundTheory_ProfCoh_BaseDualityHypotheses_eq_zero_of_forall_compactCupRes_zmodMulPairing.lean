-- Prove2me | solution 1 for GroundTheory.ProfCoh.BaseDualityHypotheses.eq_zero_of_forall_compactCupRes_zmodMulPairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:05.269136+00:00
-- url     : https://prove2.me/submissions/a10a368f-4369-490f-b55d-3cf99b18a828

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_f7.hex_5c.Thm_GroundTheory_ProfCoh_zmodToCyclic_comp_cyclicToZMod
import Theorems.hex_34.hex_7e.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_compactCupRes_zmodMulPairing_eq
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_comp
import Theorems.hex_66.hex_0e.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {ι : Type u} [Fintype ι] [Nonempty ι] {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] [∀ v, CompactSpace (H v)] [∀ v, TotallyDisconnectedSpace (H v)]
  {φ : ∀ v, H v →ₜ* G} {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {hD : ∀ d : D, n • d = 0} {t : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ ZMod n}
  {T : compactCohomologyRes φ D 3 →+ ZMod n}
open GroundTheory.ProfCoh.BaseDualityHypotheses
variable (hyp : BaseDualityHypotheses φ D hD t T)
include hyp
omit [CompactSpace G] [TotallyDisconnectedSpace G] [∀ v, CompactSpace (H v)]
  [∀ v, TotallyDisconnectedSpace (H v)] [Nonempty ι]
namespace GroundTheory.ProfCoh.BaseDualityHypotheses
theorem _root_.solution (w : compactCohomologyRes φ (zmodRep.{u} G n) 2)
    (hw : ∀ y : cohomology D 1,
      T (compactCupRes φ (zmodMulPairing n D hD) (show 2 + 1 = 3 from rfl) w y) = 0) : w = 0 := by
  obtain ⟨e⟩ := hyp.nonempty_addEquiv
  have h0 : (compactCohomologyResMap φ (zmodToCyclic D e hyp.triv) 2).hom w = 0 := by
    refine hyp.ker_right _ fun x => ?_
    have hx : x = (cohomologyMap (cyclicToZMod D e hyp.triv) 1).hom
        ((cohomologyMap (zmodToCyclic D e hyp.triv) 1).hom x) := by
      rw [← ConcreteCategory.comp_apply, ← cohomologyMap_comp, zmodToCyclic_comp_cyclicToZMod, cohomologyMap_id]
      rfl
    rw [hx, ← compactCupRes_zmodMulPairing_eq hyp e]
    exact hw _
  have hinv : (compactCohomologyResMap φ (cyclicToZMod D e hyp.triv) 2).hom
      ((compactCohomologyResMap φ (zmodToCyclic D e hyp.triv) 2).hom w) = w := by
    rw [← ConcreteCategory.comp_apply, ← compactCohomologyResMap_comp, zmodToCyclic_comp_cyclicToZMod,
      compactCohomologyResMap_id]
    rfl
  rw [← hinv, h0, map_zero]
end GroundTheory.ProfCoh.BaseDualityHypotheses
