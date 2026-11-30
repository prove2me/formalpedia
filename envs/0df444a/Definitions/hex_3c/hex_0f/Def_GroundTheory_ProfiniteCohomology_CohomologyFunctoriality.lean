-- Prove2me | Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
-- name    : GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:05:28.94055+00:00
-- url     : https://prove2.me/theorems/3c0f6685-7996-4972-8130-9f602dd174fd
-- title:
--   Cohomology Functoriality
-- statement:
--   Definitions and structural lemmas for Cohomology Functoriality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
section Discrete
theorem IsDiscreteRep.res {φ : H →* G} (hφ : Continuous φ) (A : Rep.{u} k G) [IsDiscreteRep A] :
    IsDiscreteRep (Rep.res φ A) :=
  ⟨fun a => by
    have h : (stabilizer (Rep.res φ A).ρ a : Set H) = φ ⁻¹' (stabilizer A.ρ a : Set G) := rfl
    rw [h]
    exact (GroundTheory.ProfCoh.isOpen_stabilizer A a).preimage hφ⟩
theorem continuous_subgroup_subtype (S : Subgroup G) : Continuous S.subtype :=
  continuous_subtype_val
theorem continuous_quotientGroup_mk' (N : Subgroup G) [N.Normal] :
    Continuous (QuotientGroup.mk' N) :=
  QuotientGroup.continuous_mk
instance isDiscreteRep_res_subtype (A : Rep.{u} k G) [IsDiscreteRep A] (S : Subgroup G) :
    IsDiscreteRep (Rep.res S.subtype A) :=
  IsDiscreteRep.res (continuous_subgroup_subtype S) A
instance isDiscreteRep_quotientToInvariants_of_normal (A : Rep.{u} k G) [IsDiscreteRep A]
    (N : Subgroup G) [N.Normal] : IsDiscreteRep (A.quotientToInvariants N) :=
  ⟨fun a => by
    rw [← (QuotientGroup.isQuotientMap_mk N).isOpen_preimage]
    have h : (QuotientGroup.mk ⁻¹' (stabilizer (A.quotientToInvariants N).ρ a : Set (G ⧸ N))) =
        (stabilizer A.ρ a.1 : Set G) := by
      ext g
      simp only [Set.mem_preimage, SetLike.mem_coe, mem_stabilizer]
      rw [Subtype.ext_iff]
      rfl
    rw [h]
    exact isOpen_stabilizer A a.1⟩
end Discrete
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
section Cochains
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in

theorem isLocallyConstant_cochainsMapAlong {A : Rep.{u} k G} {B : Rep.{u} k H} {φ : H →* G}
    (hφ : Continuous φ) (f : Rep.res φ A ⟶ B) {n : ℕ} {x : (Fin n → G) → A}
    (hx : IsLocallyConstant x) :
    IsLocallyConstant (((groupCohomology.cochainsMap φ f).f n).hom x) := by
  have hc : Continuous fun h : Fin n → H => (⇑φ ∘ h) :=
    continuous_pi fun i => hφ.comp (continuous_apply i)
  exact (hx.comp_continuous hc).comp _
noncomputable def cochainsMapAlong {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A]
    [IsDiscreteRep B] (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B) :
    cochainsComplex A ⟶ cochainsComplex B where
  f n := ModuleCat.ofHom (((groupCohomology.cochainsMap φ f).f n).hom.restrict
    fun _ hx => isLocallyConstant_cochainsMapAlong hφ f hx)
  comm' i j (hij : i + 1 = j) := by
    subst hij
    rw [cochainsComplex_d, cochainsComplex_d]
    ext x : 2
    apply Subtype.ext
    have h := (groupCohomology.cochainsMap φ f).comm i (i + 1)
    rw [groupCohomology.inhomogeneousCochains.d_def,
      groupCohomology.inhomogeneousCochains.d_def] at h
    exact congrArg (fun ψ => ψ.hom x.1) h
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
end Cochains
section Cohomology
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
noncomputable abbrev cocyclesMapAlong (n : ℕ) : cocycles A n ⟶ cocycles B n :=
  HomologicalComplex.cyclesMap (cochainsMapAlong φ hφ f) n
noncomputable def cohomologyMapAlong (n : ℕ) : cohomology A n ⟶ cohomology B n :=
  HomologicalComplex.homologyMap (cochainsMapAlong φ hφ f) n
end Cohomology
section Restriction
variable (A : Rep.{u} k G) [IsDiscreteRep A]
noncomputable def cohomologyRes (S : Subgroup G) (n : ℕ) :
    cohomology A n ⟶ cohomology (Rep.res S.subtype A) n :=
  cohomologyMapAlong S.subtype (continuous_subgroup_subtype S) (𝟙 _) n
end Restriction
section Inflation
variable (A : Rep.{u} k G) [IsDiscreteRep A]
noncomputable def cohomologyInfl (N : Subgroup G) [N.Normal] (n : ℕ) :
    cohomology (A.quotientToInvariants N) n ⟶ cohomology A n :=
  cohomologyMapAlong (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
    (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n
end Inflation
end GroundTheory.ProfCoh


