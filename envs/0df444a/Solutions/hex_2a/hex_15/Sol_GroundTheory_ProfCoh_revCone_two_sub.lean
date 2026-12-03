-- Prove2me | solution 1 for GroundTheory.ProfCoh.revCone_two_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T00:58:42.958448+00:00
-- url     : https://prove2.me/submissions/e98763cd-741e-4751-bdf9-a5844afc35ad

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_ab.hex_b6.Thm_GroundTheory_ProfCoh_revLC_one_sub
import Theorems.hex_17.hex_77.Thm_GroundTheory_ProfCoh_revLC_two_sub
import Theorems.hex_f3.hex_37.Thm_GroundTheory_ProfCoh_cochainsMapAlong_revHtpyTwoLC
import Theorems.hex_94.hex_45.Thm_GroundTheory_ProfCoh_compactMkSucc_sub
import Theorems.hex_69.hex_70.Thm_GroundTheory_ProfCoh_compactMkSucc_eq_iff
import Theorems.hex_6c.hex_3a.Thm_GroundTheory_ProfCoh_d_compactMkSucc
import Theorems.hex_a3.hex_da.Thm_GroundTheory_ProfCoh_revCone_f_compactMkSucc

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
theorem _root_.solution (x : (cochainsComplex A).X (1 + 1))
    (y : (piComplex fun v => cochainsComplex (Aᵥ v)).X 1)
    (hx : ((cochainsComplex A).d (1 + 1) (1 + 1 + 1)).hom x = 0)
    (hy : ((localRes φ A Aᵥ a).f (1 + 1)).hom x -
      ((piComplex fun v => cochainsComplex (Aᵥ v)).d 1 (1 + 1)).hom y = 0) :
    ((revCone φ A Aᵥ a).f (1 + 1)).hom (compactMkSucc φ A Aᵥ a x y) - compactMkSucc φ A Aᵥ a x y =
      ((compactCochains φ A Aᵥ a).d (0 + 1) (0 + 1 + 1)).hom
        (compactMkSucc φ A Aᵥ a (n := 0) (revHtpyTwoLC x) (-piRevHtpyOne Aᵥ y)) := by
  rw [revCone_f_compactMkSucc, compactMkSucc_sub, d_compactMkSucc, compactMkSucc_eq_iff]
  refine ⟨revLC_two_sub x hx, ?_⟩
  funext v
  have hv := congrFun hy v
  change ((localRes φ A Aᵥ a).f 2).hom x v -
    ((cochainsComplex (Aᵥ v)).d 1 2).hom (y v) = 0 at hv
  change ((revLC (Aᵥ v)).f 1).hom (y v) - y v =
    ((localRes φ A Aᵥ a).f 1).hom (revHtpyTwoLC x) v -
      ((cochainsComplex (Aᵥ v)).d 0 1).hom (-revHtpyOneLC (y v))
  rw [revLC_one_sub, ← sub_eq_zero.1 hv, map_neg, sub_neg_eq_add, add_comm]
  congr 1
  exact (cochainsMapAlong_revHtpyTwoLC (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (a v) x).symm
end GroundTheory.ProfCoh
