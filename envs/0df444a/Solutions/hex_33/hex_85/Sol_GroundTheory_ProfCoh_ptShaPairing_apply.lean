-- Prove2me | solution 1 for GroundTheory.ProfCoh.ptShaPairing_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:22.013277+00:00
-- url     : https://prove2.me/submissions/c16f23be-dd81-4be3-9688-e336202e7ad5

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero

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
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable {n : ℕ} (t : compactCohomologyRes φ D 3 →+ ZMod n)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : compactCohomologyRes φ M 1) (y : ptSha φ (dualRep D M) 2) :
    ptShaPairing φ D M t ⟨_, ptCompactToGlobal_mem_ptSha φ M x⟩ y =
      ptCompactDualMap φ D M t (show 1 + 2 = 3 from rfl) x y := by
  have hz := ptCompactDualMap_eq_zero_of_ptCompactToGlobal_eq_zero φ D M t
    (x := ptShaLift φ M ⟨_, ptCompactToGlobal_mem_ptSha φ M x⟩ - x) ?_ y.2
  · rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero] at hz
    exact hz
  · rw [map_sub, ptCompactToGlobal_ptShaLift, sub_self]
end GroundTheory.ProfCoh
