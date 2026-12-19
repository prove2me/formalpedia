-- Prove2me | solution 1 for GroundTheory.ProfCoh.CompactGroupDualityHypotheses.bijective_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:59:59.694302+00:00
-- url     : https://prove2.me/submissions/ffaaa11e-01ac-40cb-b9e9-e7da24e0bf2f

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_56.hex_4c.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_injective_succ
import Theorems.hex_de.hex_c8.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_surjective_succ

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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactGroupDualityHypotheses
variable (H : CompactGroupDualityHypotheses φ n D t U₀)
variable {r s : ℕ} (h₁ : r + 1 + s = 3) (h₀ : r + (s + 1) = 3)
include H
namespace GroundTheory.ProfCoh.CompactGroupDualityHypotheses
theorem _root_.solution
    (ih : ∀ (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M], (∀ m : M, n • m = 0) →
      Function.Bijective (compactDualityMap φ D h₀ t M))
    (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (compactDualityMap φ D h₁ t M) :=
  ⟨H.injective_succ h₁ h₀ ih M hM, H.surjective_succ h₁ h₀ ih M hM⟩
end GroundTheory.ProfCoh.CompactGroupDualityHypotheses
