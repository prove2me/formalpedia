-- Prove2me | solution 1 for GroundTheory.ProfCoh.ptLocalDualMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:47:14.776762+00:00
-- url     : https://prove2.me/submissions/36dbdf42-29f6-477b-bffe-d090cc4f8784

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
namespace GroundTheory.ProfCoh
theorem _root_.solution [Fintype ι] {r s : ℕ} (h : r + s = 2)
    (ξ : ∀ v, cohomology (Rep.res (φ v).toMonoidHom M) r) (y : cohomology (dualRep D M) s) :
    ptLocalDualMap φ D M inv h ξ y =
      ∑ v, ptLocalPairing φ D M inv v h (ξ v) (ptRes φ (dualRep D M) v s y) := by
  change (∑ v, (ptLocalPairing φ D M inv v h (ξ v)).comp (ptRes φ (dualRep D M) v s)) y = _
  rw [AddMonoidHom.finsetSum_apply]
  rfl
end GroundTheory.ProfCoh
