-- Prove2me | solution 1 for GroundTheory.ProfCoh.homologyMap_tateLocalMap_tateLocalCohomologyIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:44.19762+00:00
-- url     : https://prove2.me/submissions/a210a8b9-6a9d-4735-b3c2-fada69ece973

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
import Theorems.hex_e0.hex_ef.Thm_GroundTheory_ProfCoh_homologyMap_prodMapCx_prodHomologyIso_hom
import Theorems.hex_e4.hex_95.Thm_GroundTheory_ProfCoh_homologyMap_piMap_piHomologyIso_hom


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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Bᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Bᵥ v)]
  [∀ v, IsDiscreteRep (Cᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
  {b : ∀ v, Rep.res (φ v).toMonoidHom B ⟶ Bᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
  {Aᵣ Bᵣ Cᵣ : ∀ w, Rep.{u} k (F w)} [∀ w, IsDiscreteRep (Aᵣ w)] [∀ w, IsDiscreteRep (Bᵣ w)]
  [∀ w, IsDiscreteRep (Cᵣ w)] {ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w}
  {br : ∀ w, Rep.res (ψ w).toMonoidHom B ⟶ Bᵣ w} {cr : ∀ w, Rep.res (ψ w).toMonoidHom C ⟶ Cᵣ w}
variable (g : A ⟶ B) (gᵥ : ∀ v, Aᵥ v ⟶ Bᵥ v) (gᵣ : ∀ w, Aᵣ w ⟶ Bᵣ w)
  (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ b v)
  (hgr : ∀ w, ar w ≫ gᵣ w = (Rep.resFunctor (ψ w).toMonoidHom).map g ≫ br w)
omit [∀ w, Fintype (F w)]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    HomologicalComplex.homologyMap (tateLocalMap gᵥ gᵣ) n ≫ (tateLocalCohomologyIso Bᵥ Bᵣ n).hom =
      (tateLocalCohomologyIso Aᵥ Aᵣ n).hom ≫ ModuleCat.ofHom
        ((LinearMap.pi fun v => (cohomologyMap (gᵥ v) n).hom.comp (LinearMap.proj v)).prodMap
          (LinearMap.pi fun w => (cohomologyMap (gᵣ w) n).hom.comp (LinearMap.proj w))) := by
  have e1 := homologyMap_prodMapCx_prodHomologyIso_hom (piMap fun v => cochainsMap (gᵥ v))
    (piMap fun w => cochainsMap (gᵣ w)) n
  have e2 := homologyMap_piMap_piHomologyIso_hom (fun v => cochainsMap (gᵥ v)) n
  have e3 := homologyMap_piMap_piHomologyIso_hom (fun w => cochainsMap (gᵣ w)) n
  refine ModuleCat.hom_ext (LinearMap.ext fun z => Prod.ext ?_ ?_)
  · have h1 := congrArg Prod.fst (hom_apply_hom_apply_eq_of_comp_eq e1 z)
    change (localCohomologyIso Bᵥ n).hom.hom (HomologicalComplex.homologyMap (prodFst _ _) n |>.hom
        ((HomologicalComplex.homologyMap (tateLocalMap gᵥ gᵣ) n).hom z)) = _
    rw [show (HomologicalComplex.homologyMap (prodFst _ _) n).hom
        ((HomologicalComplex.homologyMap (tateLocalMap gᵥ gᵣ) n).hom z) = _ from h1]
    exact hom_apply_hom_apply_eq_of_comp_eq e2 _
  · have h2 := congrArg Prod.snd (hom_apply_hom_apply_eq_of_comp_eq e1 z)
    change (localCohomologyIso Bᵣ n).hom.hom (HomologicalComplex.homologyMap (prodSnd _ _) n |>.hom
        ((HomologicalComplex.homologyMap (tateLocalMap gᵥ gᵣ) n).hom z)) = _
    rw [show (HomologicalComplex.homologyMap (prodSnd _ _) n).hom
        ((HomologicalComplex.homologyMap (tateLocalMap gᵥ gᵣ) n).hom z) = _ from h2]
    exact hom_apply_hom_apply_eq_of_comp_eq e3 _
end GroundTheory.ProfCoh
