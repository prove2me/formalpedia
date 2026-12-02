-- Prove2me | Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:04.278153+00:00
-- url     : https://prove2.me/theorems/9887c0ed-427a-5e3f-aa70-c02af54d08ef
-- title:
--   Local Maps
-- statement:
--   Definitions and structural lemmas for Local Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
section DecompHom
variable {K E Kv Ωv : Type u} [Field K] [Field E] [Field Kv] [Field Ωv] [Algebra K E]
  [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
variable (Kv) in

noncomputable def decompHom [Normal K E] (ι : E →ₐ[K] Ωv) : Gal(Ωv/Kv) →* Gal(E/K) :=
  letI : Algebra E Ωv := ι.toRingHom.toAlgebra
  haveI : IsScalarTower K E Ωv := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)
theorem decompHom_apply [Normal K E] (ι : E →ₐ[K] Ωv) (σ : Gal(Ωv/Kv)) (x : E) :
    ι (decompHom Kv ι σ x) = σ (ι x) := by
  let _ : Algebra E Ωv := ι.toRingHom.toAlgebra
  have : IsScalarTower K E Ωv := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) E x
theorem decompHom_eq_iff [Normal K E] (ι : E →ₐ[K] Ωv) (σ : Gal(Ωv/Kv)) (τ : Gal(E/K)) :
    decompHom Kv ι σ = τ ↔ ∀ x, ι (τ x) = σ (ι x) := by
  constructor
  · rintro rfl x
    exact decompHom_apply ι σ x
  · intro h
    ext x
    apply ι.injective
    change ι _ = ι _
    rw [decompHom_apply, h]
theorem continuous_decompHom [Normal K E] (ι : E →ₐ[K] Ωv) : Continuous (decompHom Kv ι) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨L, hL, hLU⟩ := hU
  let b := Module.finBasis K L
  let T : IntermediateField Kv Ωv := IntermediateField.adjoin Kv (Set.range fun i => ι (b i))
  have hT : FiniteDimensional Kv T := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := K) ((b i : L) : E)).isIntegral.map ι).tower_top
  apply mem_nhds_iff.mpr
  refine ⟨T.fixingSubgroup, fun σ hσ => hLU ?_, T.fixingSubgroup_isOpen, one_mem _⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  have hb : ∀ i, decompHom Kv ι σ (b i : E) = b i := fun i => by
    apply ι.injective
    change ι _ = ι _
    rw [decompHom_apply]
    exact hσ _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  intro y hy
  have hy' : y = ∑ i, b.repr ⟨y, hy⟩ i • (b i : E) := by
    have := congrArg L.val (b.sum_repr ⟨y, hy⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  rw [hy', map_sum]
  simp only [map_smul, hb]
theorem decompHom_comp [Normal K E] (ι : E →ₐ[K] Ωv) (g : Gal(E/K)) (σ : Gal(Ωv/Kv)) :
    decompHom Kv (ι.comp (g : E →ₐ[K] E)) σ = g⁻¹ * decompHom Kv ι σ * g := by
  rw [decompHom_eq_iff]
  intro x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
    AlgEquiv.apply_symm_apply, decompHom_apply]
end DecompHom
section Conj
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G]
noncomputable def conjResMor (A : Rep.{u} k G) {φ φ' : H →* G} (g : G)
    (h : ∀ x, φ' x = g⁻¹ * φ x * g) : Rep.res φ A ⟶ Rep.res φ' A :=
  Rep.ofHom ⟨A.ρ g⁻¹, fun x => by
    ext a
    change A.ρ g⁻¹ (A.ρ (φ x) a) = A.ρ (φ' x) (A.ρ g⁻¹ a)
    rw [h, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group⟩
end Conj
section Local
variable {k K E Kv Ωv : Type u} [CommRing k] [Field K] [Field E] [Field Kv] [Field Ωv]
  [Algebra K E] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
  [IsGalois K E]
instance isDiscreteRep_res_decompHom (ι : E →ₐ[K] Ωv) (A : Rep.{u} k Gal(E/K)) [IsDiscreteRep A] :
    IsDiscreteRep (Rep.res (decompHom Kv ι) A) :=
  IsDiscreteRep.res (continuous_decompHom ι) A
variable (Kv) in

noncomputable def localCohomologyMap (ι : E →ₐ[K] Ωv) (A : Rep.{u} k Gal(E/K)) [IsDiscreteRep A]
    (n : ℕ) : cohomology A n ⟶ cohomology (Rep.res (decompHom Kv ι) A) n :=
  cohomologyMapAlong (decompHom Kv ι) (continuous_decompHom ι) (𝟙 _) n
end Local
section Places
open NumberField IsDedekindDomain
variable {K Ω Kv Ωv : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [Field Kv] [Field Ωv] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
variable (Kv) in

noncomputable def decompHomS (S : Set (HeightOneSpectrum (𝓞 K))) (ι : Ω →ₐ[K] Ωv) :
    Gal(Ωv/Kv) →* galUnramifiedOutside K Ω S :=
  decompHom Kv (ι.comp (maxUnramifiedOutside K Ω S).val)
end Places
end GroundTheory.ProfCoh


