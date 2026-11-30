-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMap_globalToLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:37:03.593489+00:00
-- url     : https://prove2.me/submissions/f449e559-0c97-444b-9889-06a3bee91f3d

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Theorems.hex_e4.hex_95.Thm_GroundTheory_ProfCoh_homologyMap_piMap_piHomologyIso_hom
import Theorems.hex_8c.hex_51.Thm_GroundTheory_ProfCoh_compactCohomologyMap_id
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


attribute [local simp] GroundTheory.ProfCoh.compactCohomologyMap_id

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Bᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Bᵥ v)]
  [∀ v, IsDiscreteRep (Cᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
  {b : ∀ v, Rep.res (φ v).toMonoidHom B ⟶ Bᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
variable (g : A ⟶ B) (gᵥ : ∀ v, Aᵥ v ⟶ Bᵥ v)
  (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ b v)
include hg
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    cohomologyMap g n ≫ globalToLocal φ B Bᵥ b n =
      globalToLocal φ A Aᵥ a n ≫ ModuleCat.ofHom (LinearMap.pi fun v =>
        (cohomologyMap (gᵥ v) n).hom.comp (LinearMap.proj v)) := by
  have h := congrArg (fun F => HomologicalComplex.homologyMap F n ≫ (localCohomologyIso Bᵥ n).hom)
    (localRes_naturality φ g gᵥ hg)
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc] at h
  have e1 : HomologicalComplex.homologyMap (localRes φ A Aᵥ a) n ≫
      HomologicalComplex.homologyMap (piMap fun v => cochainsMap (gᵥ v)) n ≫
        (localCohomologyIso Bᵥ n).hom =
      (HomologicalComplex.homologyMap (localRes φ A Aᵥ a) n ≫ (localCohomologyIso Aᵥ n).hom) ≫
        ModuleCat.ofHom (LinearMap.pi fun v =>
          (cohomologyMap (gᵥ v) n).hom.comp (LinearMap.proj v)) := by
    exact (congrArg (HomologicalComplex.homologyMap (localRes φ A Aᵥ a) n ≫ ·)
      (homologyMap_piMap_piHomologyIso_hom (fun v => cochainsMap (gᵥ v)) n)).trans
      (Category.assoc _ _ _).symm
  exact (congrArg (cohomologyMap g n ≫ ·)
    (homologyMap_localRes_localCohomologyIso_hom φ B Bᵥ b n).symm).trans (h.symm.trans (e1.trans
      (congrArg (· ≫ ModuleCat.ofHom (LinearMap.pi fun v =>
          (cohomologyMap (gᵥ v) n).hom.comp (LinearMap.proj v)))
        (homologyMap_localRes_localCohomologyIso_hom φ A Aᵥ a n))))
end GroundTheory.ProfCoh
