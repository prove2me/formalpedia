-- Prove2me | solution 1 for GroundTheory.ProfCoh.BaseDualityHypotheses.bijective_compactZmodDualityMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:04:42.70149+00:00
-- url     : https://prove2.me/submissions/1fbb8c18-1462-4792-8e1d-79afa43a1c5b

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_94.hex_7e.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_bijective_three
import Theorems.hex_87.hex_c4.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_bijective_zero
import Theorems.hex_7d.hex_43.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_bijective_one
import Theorems.hex_5d.hex_d4.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_injective_two
import Theorems.hex_68.hex_5b.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_surjective_two
import Theorems.hex_e5.hex_d2.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_bijective_one
import Theorems.hex_84.hex_e6.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_bijective_zero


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
omit [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh.BaseDualityHypotheses
theorem _root_.solution {r s : ℕ} (h : r + s = 3) :
    Function.Bijective (compactZmodDualityMap φ D hD T h) := by
  rcases r with _ | _ | _ | _ | r
  · obtain rfl : s = 3 := by omega
    exact hyp.bijective_zero h
  · obtain rfl : s = 2 := by omega
    exact hyp.bijective_one h
  · obtain rfl : s = 1 := by omega
    exact ⟨hyp.injective_two h, hyp.surjective_two h⟩
  · obtain rfl : s = 0 := by omega
    exact hyp.bijective_three h
  · omega
end GroundTheory.ProfCoh.BaseDualityHypotheses
