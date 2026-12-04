-- Prove2me | Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:31.765038+00:00
-- url     : https://prove2.me/theorems/55a214d5-512e-531c-8406-c5c7120ee33f
-- title:
--   Base Transport
-- statement:
--   Definitions and structural lemmas for Base Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_d2.hex_05.Thm_GroundTheory_ProfCoh_mappingCoconeNat_isIso_homologyMap_mapOfHomotopy
import Theorems.hex_d2.hex_a9.Thm_GroundTheory_ProfCoh_piLift_piProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace GroundTheory.ProfCoh

open NumberField IsDedekindDomain CategoryTheory

universe u

noncomputable section

section Cohomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]

def p2mBaseTransport_resSymmHomOfIso (e : H ≃ₜ* G) {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : Rep.res e.toMulEquiv.toMonoidHom A ≅ B) : Rep.res e.symm.toMulEquiv.toMonoidHom B ⟶ A :=
  Rep.ofHom ⟨f.inv.hom.toLinearMap, fun g => LinearMap.ext fun b => by
    change f.inv.hom (B.ρ (e.symm g) b) = A.ρ g (f.inv.hom b)
    rw [Rep.hom_comm_apply f.inv (e.symm g) b]
    change A.ρ (e (e.symm g)) _ = _
    rw [e.apply_symm_apply]⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in

theorem p2mBaseTransport_continuous_mulEquiv_toMonoidHom (e : H ≃ₜ* G) : Continuous e.toMulEquiv.toMonoidHom :=
  e.continuous_toFun

def p2mBaseTransport_cohomologyIsoOfContinuousMulEquiv (e : H ≃ₜ* G) {A : Rep.{u} k G} {B : Rep.{u} k H}
    [IsDiscreteRep A] [IsDiscreteRep B] (f : Rep.res e.toMulEquiv.toMonoidHom A ≅ B) (n : ℕ) :
    cohomology A n ≅ cohomology B n where
  hom := cohomologyMapAlong e.toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom e) f.hom n
  inv := cohomologyMapAlong e.symm.toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom e.symm)
    (p2mBaseTransport_resSymmHomOfIso e f) n
  hom_inv_id := by
    rw [← cohomologyMapAlong_comp]
    refine cohomologyMapAlong_eq_id (φ := e.toMulEquiv.toMonoidHom.comp e.symm.toMulEquiv.toMonoidHom)
      _ _ (MonoidHom.ext fun g => e.apply_symm_apply g) (fun a => ?_) n
    exact Rep.inv_hom_apply _ _ f a
  inv_hom_id := by
    rw [← cohomologyMapAlong_comp]
    refine cohomologyMapAlong_eq_id (φ := e.symm.toMulEquiv.toMonoidHom.comp e.toMulEquiv.toMonoidHom)
      _ _ (MonoidHom.ext fun h => e.symm_apply_apply h) (fun b => ?_) n
    exact Rep.hom_inv_apply _ _ f b

theorem p2mBaseTransport_cohomologyIsoOfContinuousMulEquiv_hom (e : H ≃ₜ* G) {A : Rep.{u} k G} {B : Rep.{u} k H}
    [IsDiscreteRep A] [IsDiscreteRep B] (f : Rep.res e.toMulEquiv.toMonoidHom A ≅ B) (n : ℕ) :
    (p2mBaseTransport_cohomologyIsoOfContinuousMulEquiv e f n).hom =
      cohomologyMapAlong e.toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom e) f.hom n :=
  rfl

end Cohomology
end
end GroundTheory.ProfCoh

set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
noncomputable section
section Transport
variable {k G G' : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {ι ι' : Type u} {H : ι → Type u}
  {H' : ι' → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  [∀ j, Group (H' j)] [∀ j, TopologicalSpace (H' j)] [∀ j, IsTopologicalGroup (H' j)]
  (φ : ∀ i, H i →ₜ* G) (φ' : ∀ j, H' j →ₜ* G') (θ : G ≃ₜ* G') (e : ι ≃ ι') (ψ : ∀ i, H i ≃ₜ* H' (e i))
  (hcomm : ∀ i h, θ (φ i h) = φ' (e i) (ψ i h))
section Cochains
variable {A' : Rep.{u} k G'} [IsDiscreteRep A'] {A : Rep.{u} k G} [IsDiscreteRep A]
  (f : Rep.res θ.toMulEquiv.toMonoidHom A' ⟶ A)
def transportLocalMor (i : ι) :
    Rep.res (ψ i).toMulEquiv.toMonoidHom (Rep.res (φ' (e i)).toMonoidHom A') ⟶
      Rep.res (φ i).toMonoidHom A :=
  Rep.ofHom ⟨f.hom.toLinearMap, fun h => LinearMap.ext fun a => by
    change f.hom (A'.ρ (φ' (e i) (ψ i h)) a) = A.ρ (φ i h) (f.hom a)
    rw [← hcomm]
    exact Rep.hom_comm_apply f (φ i h) a⟩
abbrev transportGlobal : cochainsComplex A' ⟶ cochainsComplex A :=
  cochainsMapAlong θ.toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom θ) f
def transportLocal :
    piComplex (fun j => cochainsComplex (Rep.res (φ' j).toMonoidHom A')) ⟶
      piComplex (fun i => cochainsComplex (Rep.res (φ i).toMonoidHom A)) :=
  piLift fun i => piProj (fun j => cochainsComplex (Rep.res (φ' j).toMonoidHom A')) (e i) ≫
    cochainsMapAlong (ψ i).toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i))
      (transportLocalMor φ φ' θ e ψ hcomm f i)
theorem localRes_transportLocal :
    localRes φ' A' (fun j => Rep.res (φ' j).toMonoidHom A') (fun _ => 𝟙 _) ≫
        transportLocal φ φ' θ e ψ hcomm f =
      transportGlobal θ f ≫ localRes φ A (fun i => Rep.res (φ i).toMonoidHom A) (fun _ => 𝟙 _) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun i => cochainOf_injective (funext fun σ => ?_))
  change f.hom (cochainOf A' x (⇑(φ' (e i)) ∘ ⇑(ψ i) ∘ σ)) = f.hom (cochainOf A' x (⇑θ ∘ ⇑(φ i) ∘ σ))
  congr 2
  funext j
  exact (hcomm i (σ j)).symm
def compactTransportCochains :
    compactCochains φ' A' (fun j => Rep.res (φ' j).toMonoidHom A') (fun _ => 𝟙 _) ⟶
      compactCochains φ A (fun i => Rep.res (φ i).toMonoidHom A) (fun _ => 𝟙 _) :=
  mappingCoconeNat.mapOfHomotopy (Homotopy.ofEq (localRes_transportLocal φ φ' θ e ψ hcomm f))
def compactTransport (n : ℕ) : compactCohomologyRes φ' A' n ⟶ compactCohomologyRes φ A n :=
  HomologicalComplex.homologyMap (compactTransportCochains φ φ' θ e ψ hcomm f) n
def transportLocalCohomology (n : ℕ) :
    ModuleCat.of k (∀ j, cohomology (Rep.res (φ' j).toMonoidHom A') n) ⟶
      ModuleCat.of k (∀ i, cohomology (Rep.res (φ i).toMonoidHom A) n) :=
  ModuleCat.ofHom (LinearMap.pi fun i => (cohomologyMapAlong (ψ i).toMulEquiv.toMonoidHom
    (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i)) (transportLocalMor φ φ' θ e ψ hcomm f i) n).hom.comp
      (LinearMap.proj (e i)))
omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in

theorem homologyMap_transportLocal_localCohomologyIso (n : ℕ) :
    HomologicalComplex.homologyMap (transportLocal φ φ' θ e ψ hcomm f) n ≫
        (localCohomologyIso (fun i => Rep.res (φ i).toMonoidHom A) n).hom =
      (localCohomologyIso (fun j => Rep.res (φ' j).toMonoidHom A') n).hom ≫
        transportLocalCohomology φ φ' θ e ψ hcomm f n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun i => ?_)
  change (HomologicalComplex.homologyMap (piProj _ i) n).hom
      ((HomologicalComplex.homologyMap (transportLocal φ φ' θ e ψ hcomm f) n).hom z) =
    (cohomologyMapAlong (ψ i).toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i))
      (transportLocalMor φ φ' θ e ψ hcomm f i) n).hom
        ((HomologicalComplex.homologyMap (piProj _ (e i)) n).hom z)
  rw [hom_apply_hom_apply_of_comp_eq (HomologicalComplex.homologyMap_comp _ _ n).symm z, transportLocal,
    piLift_piProj, HomologicalComplex.homologyMap_comp]
  rfl
end Cochains
section Iso
variable {A' : Rep.{u} k G'} [IsDiscreteRep A'] {A : Rep.{u} k G} [IsDiscreteRep A]
  (f : Rep.res θ.toMulEquiv.toMonoidHom A' ≅ A)
def transportLocalIso (i : ι) :
    Rep.res (ψ i).toMulEquiv.toMonoidHom (Rep.res (φ' (e i)).toMonoidHom A') ≅
      Rep.res (φ i).toMonoidHom A where
  hom := transportLocalMor φ φ' θ e ψ hcomm f.hom i
  inv := Rep.ofHom ⟨f.inv.hom.toLinearMap, fun h => LinearMap.ext fun a => by
    change f.inv.hom (A.ρ (φ i h) a) = A'.ρ (φ' (e i) (ψ i h)) (f.inv.hom a)
    rw [← hcomm]
    exact Rep.hom_comm_apply f.inv (φ i h) a⟩
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => by
    change f.inv.hom (f.hom.hom (a : A')) = (a : A')
    exact Rep.inv_hom_apply _ _ f a))
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => by
    change f.hom.hom (f.inv.hom (a : A)) = (a : A)
    exact Rep.hom_inv_apply _ _ f a))
omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
theorem transportLocalCohomology_bijective (n : ℕ) :
    Function.Bijective (transportLocalCohomology φ φ' θ e ψ hcomm f.hom n).hom := by
  have hc : ∀ i, Function.Bijective (cohomologyMapAlong (ψ i).toMulEquiv.toMonoidHom
      (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i)) (transportLocalMor φ φ' θ e ψ hcomm f.hom i) n).hom :=
    fun i => ((p2mBaseTransport_cohomologyIsoOfContinuousMulEquiv (ψ i) (transportLocalIso φ φ' θ e ψ hcomm f i) n).toLinearEquiv).bijective
  have h1 : Function.Bijective (fun ξ : ∀ j, cohomology (Rep.res (φ' j).toMonoidHom A') n =>
      fun i => ξ (e i)) :=
    (Equiv.piCongrLeft (fun j => cohomology (Rep.res (φ' j).toMonoidHom A') n) e).symm.bijective
  exact (Function.Bijective.piMap hc).comp h1
instance isIso_homologyMap_transportGlobal (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (transportGlobal θ f.hom) n) :=
  (p2mBaseTransport_cohomologyIsoOfContinuousMulEquiv θ f n).isIso_hom
instance isIso_homologyMap_transportLocal (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (transportLocal φ φ' θ e ψ hcomm f.hom) n) := by
  have hb := transportLocalCohomology_bijective φ φ' θ e ψ hcomm f n
  have : IsIso (transportLocalCohomology φ φ' θ e ψ hcomm f.hom n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have h := homologyMap_transportLocal_localCohomologyIso φ φ' θ e ψ hcomm f.hom n
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance
instance isIso_compactTransport (n : ℕ) : IsIso (compactTransport φ φ' θ e ψ hcomm f.hom n) :=
  mappingCoconeNat.isIso_homologyMap_mapOfHomotopy _
    (isIso_homologyMap_transportGlobal θ f) (isIso_homologyMap_transportLocal φ φ' θ e ψ hcomm f) n
def compactTransportIso (n : ℕ) : compactCohomologyRes φ' A' n ≅ compactCohomologyRes φ A n :=
  asIso (compactTransport φ φ' θ e ψ hcomm f.hom n)
end Iso
section CupGeneral
variable {K₁ K₂ : Type u} [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [Group K₂]
  [TopologicalSpace K₂] [IsTopologicalGroup K₂] (ι₀ : K₁ →* K₂) (hι₀ : Continuous ι₀)
  {A B C : Rep.{u} k K₂} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {A₁ B₁ C₁ : Rep.{u} k K₁} [IsDiscreteRep A₁] [IsDiscreteRep B₁] [IsDiscreteRep C₁]
  (a : Rep.res ι₀ A ⟶ A₁) (b : Rep.res ι₀ B ⟶ B₁) (c : Rep.res ι₀ C ⟶ C₁) (μ : A ⊗ B ⟶ C)
  (μ₁ : A₁ ⊗ B₁ ⟶ C₁) (hμ : (Rep.resFunctor ι₀).map μ ≫ c = resTensorHom ι₀ a b ≫ μ₁)
end CupGeneral
section Cup
variable {A' B' C' : Rep.{u} k G'} [IsDiscreteRep A'] [IsDiscreteRep B'] [IsDiscreteRep C']
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  (fA : Rep.res θ.toMulEquiv.toMonoidHom A' ⟶ A) (fB : Rep.res θ.toMulEquiv.toMonoidHom B' ⟶ B)
  (fC : Rep.res θ.toMulEquiv.toMonoidHom C' ⟶ C) (μ' : A' ⊗ B' ⟶ C') (μ : A ⊗ B ⟶ C)
  (hμ : (Rep.resFunctor θ.toMulEquiv.toMonoidHom).map μ' ≫ fC =
    resTensorHom θ.toMulEquiv.toMonoidHom fA fB ≫ μ)
end Cup
end Transport
end
end GroundTheory.ProfCoh


