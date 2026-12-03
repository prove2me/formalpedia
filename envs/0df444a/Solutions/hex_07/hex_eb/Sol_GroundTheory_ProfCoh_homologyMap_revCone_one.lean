-- Prove2me | solution 1 for GroundTheory.ProfCoh.homologyMap_revCone_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T01:12:24.214732+00:00
-- url     : https://prove2.me/submissions/08b2c933-ce12-4383-a5d6-0bacf1453da0

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_64.hex_6b.Thm_GroundTheory_ProfCoh_homologyMap_hom_apply_eq_self
import Theorems.hex_d8.hex_46.Thm_GroundTheory_ProfCoh_d_iCycles_hom_apply
import Theorems.hex_50.hex_f5.Thm_GroundTheory_ProfCoh_revCone_one_sub
import Theorems.hex_fc.hex_6c.Thm_GroundTheory_ProfCoh_cocycle_components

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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
namespace GroundTheory.ProfCoh
theorem _root_.solution (y : compactCohomology φ A Aᵥ a 1) :
    (HomologicalComplex.homologyMap (revCone φ A Aᵥ a) 1).hom y = y :=
  homologyMap_hom_apply_eq_self (revCone φ A Aᵥ a) 0 (fun z => by
    obtain ⟨hx, hy⟩ := cocycle_components φ A Aᵥ a _ (d_iCycles_hom_apply _ (0 + 1) (0 + 1 + 1) z)
    exact ⟨_, revCone_one_sub φ A Aᵥ a _ _ hx hy⟩) y
end GroundTheory.ProfCoh
