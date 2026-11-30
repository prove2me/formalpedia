-- Prove2me | solution 1 for GroundTheory.ProfCoh.tateGlobalZeroToLocal_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:55.467361+00:00
-- url     : https://prove2.me/submissions/a45febd6-d8a8-442e-a127-95285f344885

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Theorems.hex_8c.hex_12.Thm_GroundTheory_ProfCoh_tateLocalCohomologyIso_hom_apply
import Theorems.hex_97.hex_9d.Thm_GroundTheory_ProfCoh_localCohomologyIso_homologyMap_normCochains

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
  (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
  (Aᵣ : ∀ w, Rep.{u} k (F w)) [∀ w, IsDiscreteRep (Aᵣ w)]
  (ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : cohomology A 0) (e : ∀ w, Aᵣ w) :
    (tateGlobalZeroToLocal φ ψ A Aᵥ a Aᵣ ar).hom (x, e) =
      ((globalToLocal φ A Aᵥ a 0).hom x,
        (globalToLocal ψ A Aᵣ ar 0).hom x + fun w => normClass (Aᵣ w) (e w)) := by
  set z := (tateGlobalCohomologyZeroIso A Aᵣ).inv.hom (x, e) with hz
  have hze : (tateGlobalCohomologyZeroIso A Aᵣ).hom.hom z = (x, e) :=
    hom_apply_hom_apply_of_comp_eq (Iso.inv_hom_id (tateGlobalCohomologyZeroIso A Aᵣ))
      (show ModuleCat.of k (cohomology A 0 × ∀ w, Aᵣ w) from (x, e))
  have hx : (HomologicalComplex.homologyMap (prodFst _ _) 0).hom z = x := congrArg Prod.fst hze
  have he : (degZeroHomologyIso (ModuleCat.of k (∀ w, Aᵣ w))).hom.hom
      ((HomologicalComplex.homologyMap (prodSnd _ _) 0).hom z) = e := congrArg Prod.snd hze
  change (tateLocalCohomologyIso Aᵥ Aᵣ 0).hom.hom
    ((HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) 0).hom z) = _
  rw [tateLocalCohomologyIso_hom_apply]
  refine Prod.ext ?_ ?_
  · have e1 : HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) 0 ≫
        HomologicalComplex.homologyMap (prodFst _ _) 0 ≫ (localCohomologyIso Aᵥ 0).hom =
        HomologicalComplex.homologyMap (prodFst _ _) 0 ≫ globalToLocal φ A Aᵥ a 0 := by
      rw [← HomologicalComplex.homologyMap_comp_assoc, tateCompactRes_prodFst,
        HomologicalComplex.homologyMap_comp_assoc, homologyMap_localRes_localCohomologyIso_hom]
    rw [← hx]
    exact hom_apply_hom_apply_of_comp_eq e1 z
  · have e2 : HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) 0 ≫
        HomologicalComplex.homologyMap (prodSnd _ _) 0 =
        HomologicalComplex.homologyMap (prodFst _ _) 0 ≫
            HomologicalComplex.homologyMap (localRes ψ A Aᵣ ar) 0 +
          HomologicalComplex.homologyMap (prodSnd _ _) 0 ≫
            HomologicalComplex.homologyMap (normCochains Aᵣ) 0 := by
      rw [← HomologicalComplex.homologyMap_comp, tateCompactRes_prodSnd,
        HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
        HomologicalComplex.homologyMap_comp]
    change (localCohomologyIso Aᵣ 0).hom.hom
      ((HomologicalComplex.homologyMap (prodSnd _ _) 0).hom
        ((HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) 0).hom z)) = _
    rw [hom_apply_hom_apply_of_comp_eq e2 z, ModuleCat.hom_add, LinearMap.add_apply, map_add]
    congr 1
    · rw [← hx]
      exact hom_apply_hom_apply_of_comp_eq
        (homologyMap_localRes_localCohomologyIso_hom ψ A Aᵣ ar 0) _
    · rw [← he]
      exact localCohomologyIso_homologyMap_normCochains Aᵣ _
end GroundTheory.ProfCoh
