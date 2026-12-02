-- Prove2me | Definitions.hex_46.hex_9f.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps
-- name    : GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:45.699712+00:00
-- url     : https://prove2.me/theorems/469f2b9b-8459-529c-a650-465665142f27
-- title:
--   Descent Maps
-- statement:
--   Definitions and structural lemmas for Descent Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/DescentMaps.lean

import Mathlib
import Definitions.hex_58.hex_a0.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Descent
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
section Square
variable {k : Type u} [CommRing k] {H G' G : Type u} [Group H] [Group G'] [Group G] [TopologicalSpace H]
  [TopologicalSpace G'] [TopologicalSpace G] [IsTopologicalGroup H] [IsTopologicalGroup G'] [IsTopologicalGroup G]
end Square
section Descend
variable {k H G Q Q' : Type u} [CommRing k] [Group H] [Group G] [Group Q] [Group Q'] [TopologicalSpace H]
  [TopologicalSpace G] [TopologicalSpace Q] [TopologicalSpace Q']
  (π : G →ₜ* Q) (hπ : Function.Surjective π) (A : Rep.{u} k G) (hA : ∀ g, π g = 1 → A.ρ g = 1)
def descendLocalMor (φ : H →ₜ* G) (φ' : H →ₜ* Q) (hc : ∀ σ, π (φ σ) = φ' σ) :
    Rep.res φ'.toMonoidHom (descendRep π hπ A hA) ⟶ Rep.res φ.toMonoidHom A :=
  Rep.ofHom ⟨LinearMap.id, fun σ => by
    ext a
    change descendRepρ π hπ A hA (φ' σ) a = A.ρ (φ σ) a
    rw [← hc, descendRepρ_apply]⟩
def descendLocalMorInv (φ : H →ₜ* G) (φ' : H →ₜ* Q) (hc : ∀ σ, π (φ σ) = φ' σ) :
    Rep.res φ.toMonoidHom A ⟶ Rep.res φ'.toMonoidHom (descendRep π hπ A hA) :=
  Rep.ofHom ⟨LinearMap.id, fun σ => by
    ext a
    change A.ρ (φ σ) a = descendRepρ π hπ A hA (φ' σ) a
    rw [← hc, descendRepρ_apply]⟩
def descendTransMor (π' : G →ₜ* Q') (hπ' : Function.Surjective π') (hA' : ∀ g, π' g = 1 → A.ρ g = 1)
    (ρ : Q' →ₜ* Q) (hρ : ∀ g, ρ (π' g) = π g) :
    Rep.res ρ.toMonoidHom (descendRep π hπ A hA) ⟶ descendRep π' hπ' A hA' :=
  Rep.ofHom ⟨LinearMap.id, fun q => by
    obtain ⟨g, rfl⟩ := hπ' q
    ext a
    change descendRepρ π hπ A hA (ρ (π' g)) a = descendRepρ π' hπ' A hA' (π' g) a
    rw [hρ, descendRepρ_apply, descendRepρ_apply]⟩
variable {D : Rep.{u} k G} {DQ : Rep.{u} k Q}
def descendDualMor (e : Rep.res π.toMonoidHom DQ ⟶ D) :
    Rep.res π.toMonoidHom (dualRep DQ (descendRep π hπ A hA)) ⟶ dualRep D A :=
  Rep.ofHom ⟨{ toFun := fun f => e.hom.toLinearMap ∘ₗ (f : A →ₗ[k] DQ)
               map_add' := fun f g => LinearMap.comp_add _ _ _
               map_smul' := fun r f => LinearMap.comp_smul _ _ _ }, fun g => by
    refine LinearMap.ext fun f => LinearMap.ext fun m => ?_
    change e.hom (DQ.ρ (π g) (f (descendRepρ π hπ A hA (π g)⁻¹ m))) = D.ρ g (e.hom (f (A.ρ g⁻¹ m)))
    rw [← map_inv, descendRepρ_apply]
    exact Rep.hom_comm_apply e g _⟩
def descendDualLocalMor (e : Rep.res π.toMonoidHom DQ ⟶ D) (φ : H →ₜ* G) (φ' : H →ₜ* Q)
    (hc : ∀ σ, π (φ σ) = φ' σ) :
    Rep.res φ'.toMonoidHom (dualRep DQ (descendRep π hπ A hA)) ⟶ Rep.res φ.toMonoidHom (dualRep D A) :=
  Rep.ofHom ⟨(descendDualMor π hπ A hA e).hom.toLinearMap, fun σ => by
    refine LinearMap.ext fun f => ?_
    change (descendDualMor π hπ A hA e).hom ((dualRep DQ (descendRep π hπ A hA)).ρ (φ' σ) f) =
      (dualRep D A).ρ (φ σ) ((descendDualMor π hπ A hA e).hom f)
    rw [← hc]
    exact Rep.hom_comm_apply (descendDualMor π hπ A hA e) (φ σ) f⟩
variable {DQ' : Rep.{u} k Q'}
def descendDualTransMor (π' : G →ₜ* Q') (hπ' : Function.Surjective π') (hA' : ∀ g, π' g = 1 → A.ρ g = 1)
    (ρ : Q' →ₜ* Q) (hρ : ∀ g, ρ (π' g) = π g) (e' : Rep.res ρ.toMonoidHom DQ ⟶ DQ') :
    Rep.res ρ.toMonoidHom (dualRep DQ (descendRep π hπ A hA)) ⟶ dualRep DQ' (descendRep π' hπ' A hA') :=
  Rep.ofHom ⟨{ toFun := fun f => e'.hom.toLinearMap ∘ₗ (f : A →ₗ[k] DQ)
               map_add' := fun f g => LinearMap.comp_add _ _ _
               map_smul' := fun r f => LinearMap.comp_smul _ _ _ }, fun q => by
    obtain ⟨g, rfl⟩ := hπ' q
    refine LinearMap.ext fun f => LinearMap.ext fun m => ?_
    change e'.hom (DQ.ρ (ρ (π' g)) (f (descendRepρ π hπ A hA (ρ (π' g))⁻¹ m))) =
      DQ'.ρ (π' g) (e'.hom (f (descendRepρ π' hπ' A hA' (π' g)⁻¹ m)))
    have h1 : (ρ (π' g))⁻¹ = π g⁻¹ := by rw [hρ, map_inv]
    have h2 : (π' g)⁻¹ = π' g⁻¹ := (map_inv π' g).symm
    rw [h1, h2, descendRepρ_apply, descendRepρ_apply]
    exact Rep.hom_comm_apply e' (π' g) _⟩
end Descend
end
end GroundTheory.ProfCoh


