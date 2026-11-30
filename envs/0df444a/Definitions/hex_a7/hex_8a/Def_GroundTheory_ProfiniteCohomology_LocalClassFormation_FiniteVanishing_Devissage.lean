-- Prove2me | Definitions.hex_a7.hex_8a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:54:47.582655+00:00
-- url     : https://prove2.me/theorems/a78aec16-7781-5451-be19-e5cd095712e5
-- title:
--   Devissage
-- statement:
--   Definitions and structural lemmas for Devissage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
section Exact
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end Exact
section Coker
variable {k G : Type u} [CommRing k] [Group G] {A B : Rep.{u} k G} (i : A ⟶ B)
theorem range_hom_le_comap (g : G) :
    LinearMap.range i.hom.toLinearMap ≤ (LinearMap.range i.hom.toLinearMap).comap (B.ρ g) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨A.ρ g a, Rep.hom_comm_apply i g a⟩
def cokerShortComplex : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk i (Rep.mkQ B _ (range_hom_le_comap i)) (by
    ext a
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩)
end Coker
section SubgroupOf
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U V : Subgroup G} (h : V ≤ U)
abbrev subgroupOfTransport (B : Rep.{u} k (V.subgroupOf U)) : Rep.{u} k V :=
  Rep.res (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom B
def subgroupOfTransportHom (B : Rep.{u} k (V.subgroupOf U)) :
    Rep.res (Subgroup.subgroupOfEquivOfLe h).toMonoidHom (subgroupOfTransport h B) ⟶ B :=
  Rep.ofHom ⟨LinearMap.id, fun g => by
    ext b
    exact congrArg (fun τ => B.ρ τ b) ((Subgroup.subgroupOfEquivOfLe h).symm_apply_apply g)⟩
instance isDiscreteRep_subgroupOfTransport (B : Rep.{u} k (V.subgroupOf U)) [IsDiscreteRep B] :
    IsDiscreteRep (subgroupOfTransport h B) :=
  IsDiscreteRep.res (continuous_subgroupOfEquivOfLe_symm h) B
def cohomologySubgroupOfIso (B : Rep.{u} k (V.subgroupOf U)) [IsDiscreteRep B] (r : ℕ) :
    cohomology (subgroupOfTransport h B) r ≅ cohomology B r :=
  haveI := isIso_cohomologyMapAlong_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h)
    (continuous_subgroupOfEquivOfLe h) (continuous_subgroupOfEquivOfLe_symm h)
    (subgroupOfTransportHom h B) Function.bijective_id r
  asIso (cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
    (continuous_subgroupOfEquivOfLe h) (subgroupOfTransportHom h B) r)
end SubgroupOf
section Devissage
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end Devissage
end GroundTheory.ProfCoh


