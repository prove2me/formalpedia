-- Prove2me | solution 1 for GroundTheory.ProfCoh.PoitouTateDualityHypotheses.injective_ptGlobalToLocal_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:17:07.572389+00:00
-- url     : https://prove2.me/submissions/5c2603c6-8835-4caf-aa62-b797bf3f0a7b

import Mathlib
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract
import Definitions.hex_d8.hex_4b.Def_GroundTheory_ProfiniteCohomology_PoitouTate_General
import Theorems.hex_8f.hex_ad.Thm_GroundTheory_ProfCoh_PoitouTateDualityHypotheses_subsingleton_compactCohomologyRes_zero
import Theorems.hex_cc.hex_79.Thm_GroundTheory_ProfCoh_PoitouTateHypotheses_subsingleton_compactCohomologyRes_zero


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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]
  {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (t : compactCohomologyRes φ D 3 →+ ZMod n)
  (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
open GroundTheory.ProfCoh.PoitouTateDualityHypotheses
variable {φ D t inv} (P : PoitouTateDualityHypotheses φ D t inv)
include P
namespace GroundTheory.ProfCoh.PoitouTateDualityHypotheses
theorem _root_.solution (hM : ∀ m : M, n • m = 0) :
    Function.Injective (ptGlobalToLocal φ M 0).hom := by
  have := P.subsingleton_compactCohomologyRes_zero M hM
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := (ptExact_global φ M 0 x).1 hx
  rw [Subsingleton.elim z 0]
  exact map_zero _
end GroundTheory.ProfCoh.PoitouTateDualityHypotheses
