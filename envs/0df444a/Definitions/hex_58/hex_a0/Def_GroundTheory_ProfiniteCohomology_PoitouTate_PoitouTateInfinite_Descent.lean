-- Prove2me | Definitions.hex_58.hex_a0.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Descent
-- name    : GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Descent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:35.412853+00:00
-- url     : https://prove2.me/theorems/58a0a14e-e331-5ead-96de-cbab26a05187
-- title:
--   Descent
-- statement:
--   Definitions and structural lemmas for Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Descent.lean

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer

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
open CategoryTheory groupCohomology
universe u
section Descend
variable {k G Q : Type u} [CommRing k] [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q]
omit [TopologicalSpace G] [TopologicalSpace Q] in

theorem ρ_eq_of_map_eq (π : G →* Q) (A : Rep.{u} k G) (hA : ∀ g, π g = 1 → A.ρ g = 1) {a b : G}
    (h : π a = π b) : A.ρ a = A.ρ b := by
  have hab : π (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  calc A.ρ a = A.ρ a * A.ρ (a⁻¹ * b) := by rw [hA _ hab, mul_one]
    _ = A.ρ b := by rw [← map_mul, mul_inv_cancel_left]
noncomputable def descendRepρ (π : G →ₜ* Q) (hπ : Function.Surjective π) (A : Rep.{u} k G)
    (hA : ∀ g, π g = 1 → A.ρ g = 1) : Representation k Q A where
  toFun q := A.ρ (Function.surjInv hπ q)
  map_one' := by
    rw [ρ_eq_of_map_eq π.toMonoidHom A hA (b := 1) (by
      change π (Function.surjInv hπ 1) = π 1
      rw [Function.surjInv_eq hπ, map_one]), map_one]
  map_mul' q q' := by
    rw [← map_mul]
    refine ρ_eq_of_map_eq π.toMonoidHom A hA ?_
    change π (Function.surjInv hπ (q * q')) = π (Function.surjInv hπ q * Function.surjInv hπ q')
    rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
theorem descendRepρ_apply (π : G →ₜ* Q) (hπ : Function.Surjective π) (A : Rep.{u} k G)
    (hA : ∀ g, π g = 1 → A.ρ g = 1) (g : G) : descendRepρ π hπ A hA (π g) = A.ρ g :=
  ρ_eq_of_map_eq π.toMonoidHom A hA (Function.surjInv_eq hπ (π g))
noncomputable abbrev descendRep (π : G →ₜ* Q) (hπ : Function.Surjective π) (A : Rep.{u} k G)
    (hA : ∀ g, π g = 1 → A.ρ g = 1) : Rep.{u} k Q :=
  Rep.of (descendRepρ π hπ A hA)
variable (π : G →ₜ* Q) (hπ : Function.Surjective π) (A : Rep.{u} k G) (hA : ∀ g, π g = 1 → A.ρ g = 1)
noncomputable def resDescendRepIso : Rep.res π.toMonoidHom (descendRep π hπ A hA) ≅ A where
  hom := Rep.ofHom ⟨LinearMap.id, fun g => by
    ext a
    change descendRepρ π hπ A hA (π g) a = A.ρ g a
    rw [descendRepρ_apply]⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun g => by
    ext a
    change A.ρ g a = descendRepρ π hπ A hA (π g) a
    rw [descendRepρ_apply]⟩
  hom_inv_id := rfl
  inv_hom_id := rfl
theorem isDiscreteRep_descendRep (hq : Topology.IsQuotientMap π) [IsDiscreteRep A] :
    IsDiscreteRep (descendRep π hπ A hA) where
  isOpen_stabilizer a := by
    rw [← hq.isOpen_preimage]
    have e : (⇑π ⁻¹' (stabilizer (descendRepρ π hπ A hA) a : Set Q)) = (stabilizer A.ρ a : Set G) := by
      ext g
      change descendRepρ π hπ A hA (π g) a = a ↔ A.ρ g a = a
      rw [descendRepρ_apply]
    rw [e]
    exact isOpen_stabilizer A a
include hπ in

theorem isQuotientMap_of_compactSpace [CompactSpace G] [T2Space Q] :
    Topology.IsQuotientMap π :=
  π.continuous.isClosedMap.isQuotientMap π.continuous hπ
instance [CompactSpace G] [T2Space Q] [IsDiscreteRep A] : IsDiscreteRep (descendRep π hπ A hA) :=
  isDiscreteRep_descendRep π hπ A hA (isQuotientMap_of_compactSpace π hπ)
end Descend
section Cohomology
variable {k G Q : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable (π : G →ₜ* Q) (hπ : Function.Surjective π) {B : Rep.{u} k Q} {A : Rep.{u} k G}
  [IsDiscreteRep A] [IsDiscreteRep B] (f : Rep.res π.toMonoidHom B ⟶ A)
end Cohomology
section Profinite
variable {k G Q : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
end Profinite
end GroundTheory.ProfCoh


