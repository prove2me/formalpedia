-- Prove2me | Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
-- name    : GroundTheory_ProfiniteCohomology_Colimit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:30.286393+00:00
-- url     : https://prove2.me/theorems/af8d54e5-6ba8-5aea-8dc9-dcb6b6826402
-- title:
--   Colimit
-- statement:
--   Definitions and structural lemmas for Colimit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Colimit.lean

import Mathlib
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_f7.hex_e8.Thm_GroundTheory_ProfCoh_exists_openNormalSubgroup_factor_fin_of_isLocallyConstant
import Theorems.hex_5f.hex_4b.Thm_GroundTheory_ProfCoh_invariants_comp_subtype_antitone
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_f1.hex_10.Thm_GroundTheory_ProfCoh_isDiscreteRep_iff_forall_exists_openNormalSubgroup
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace OpenNormalSubgroup
omit [IsTopologicalGroup G] in

theorem exists_le_of_finite {ι : Type*} [Finite ι] (V : ι → OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, ∀ i, W ≤ V i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨W, hW⟩ := Finset.exists_le (α := (OpenNormalSubgroup G)ᵒᵈ)
    (Finset.univ.image fun i => OrderDual.toDual (V i))
  exact ⟨OrderDual.ofDual W, fun i => hW _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
end OpenNormalSubgroup
section Level
variable (A : Rep.{u} k G) [IsDiscreteRep A]
theorem inflationCochains_f_injective (U : OpenNormalSubgroup G) (n : ℕ) :
    Function.Injective ((inflationCochains A U).f n).hom := by
  intro x y hxy
  apply inhomogeneousCochains.ext
  intro q
  have h : ((x fun i => (((q i).out : G) : G ⧸ (U : Subgroup G))) : A) =
      ((y fun i => (((q i).out : G) : G ⧸ (U : Subgroup G))) : A) :=
    congrArg (fun c => ((cochainsComplexι A).f n).hom c fun i => (q i).out) hxy
  simp only [QuotientGroup.out_eq'] at h
  exact Subtype.ext h
variable [CompactSpace G] [TotallyDisconnectedSpace G]
theorem exists_inflationCochains_f_eq (n : ℕ) (x : (cochainsComplex A).X n) :
    ∃ (U : OpenNormalSubgroup G)
      (y : (inhomogeneousCochains (A.quotientToInvariants (U : Subgroup G))).X n),
      ((inflationCochains A U).f n).hom y = x := by
  have hx : IsLocallyConstant (((cochainsComplexι A).f n).hom x : (Fin n → G) → A) :=
    (show locallyConstantCochains A n from x).2
  obtain ⟨U₁, g, hg⟩ := exists_openNormalSubgroup_factor_fin_of_isLocallyConstant hx
  have hV : ∀ p, ∃ V : OpenNormalSubgroup G,
      g p ∈ Representation.invariants (A.ρ.comp (V : Subgroup G).subtype) := fun p =>
    (isDiscreteRep_iff_forall_exists_openNormalSubgroup A).1 ‹_› (g p)
  choose V hV using hV
  obtain ⟨W, hW⟩ := OpenNormalSubgroup.exists_le_of_finite V
  have hU₁ : W ⊓ U₁ ≤ U₁ := inf_le_right
  refine ⟨W ⊓ U₁, fun q => ⟨g fun i => quotientMapOfLE hU₁ (q i),
    invariants_comp_subtype_antitone A (fun _ hz => (inf_le_left.trans (hW _)) hz) (hV _)⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι A).f n)).1 inferInstance
  funext h
  rw [inflationCochains_f_hom_apply]
  exact (congrFun hg h).symm
theorem inflationCochainsCocone_surj (n : ℕ) (x : (inflationCochainsCocone A).pt.X n) :
    ∃ (U : (OpenNormalSubgroup G)ᵒᵖ) (y : ((levelCochains A).obj U).X n),
      (((inflationCochainsCocone A).ι.app U).f n).hom y = x := by
  obtain ⟨U, y, hy⟩ := exists_inflationCochains_f_eq A n x
  exact ⟨Opposite.op U, y, hy⟩
omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem inflationCochainsCocone_inj (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ)
    (y : ((levelCochains A).obj U).X n)
    (hy : (((inflationCochainsCocone A).ι.app U).f n).hom y = 0) :
    ∃ (V : (OpenNormalSubgroup G)ᵒᵖ) (f : U ⟶ V), (((levelCochains A).map f).f n).hom y = 0 := by
  refine ⟨U, 𝟙 U, ?_⟩
  simp only [CategoryTheory.Functor.map_id, HomologicalComplex.id_f, ModuleCat.hom_id,
    LinearMap.id_apply]
  exact inflationCochains_f_injective A U.unop n (hy.trans (map_zero _).symm)
noncomputable def isColimitInflationCocone (n : ℕ) : IsColimit (inflationCocone A n) :=
  isColimitHomologyMapCocone (inflationCochainsCocone A) n (inflationCochainsCocone_surj A)
    (inflationCochainsCocone_inj A)
noncomputable def cohomologyIsoColimit (n : ℕ) : cohomology A n ≅ colimit (levelFunctor A n) :=
  (isColimitInflationCocone A n).coconePointUniqueUpToIso (colimit.isColimit _)
end Level
end GroundTheory.ProfCoh


