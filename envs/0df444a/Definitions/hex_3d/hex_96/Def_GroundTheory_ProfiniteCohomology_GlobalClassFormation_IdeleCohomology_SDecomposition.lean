-- Prove2me | Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:53:36.902084+00:00
-- url     : https://prove2.me/theorems/3d964b1b-cc5b-5626-b3c1-ef63696d787d
-- title:
--   SDecomposition
-- statement:
--   Definitions and structural lemmas for SDecomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_4f.hex_f4.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedAbove_snd_of_not
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_ee.hex_62.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedAbove_snd
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_c4.hex_69.Thm_GroundTheory_Global_IdeleGroup_finiteEmbedAbove_smul
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_76.hex_44.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup
import Theorems.hex_bb.hex_52.Thm_GroundTheory_Global_IdeleGroup_sIdelesToProduct_smul
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_66.hex_29.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroup_le_sIdeles
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_ProfCoh_groupCohomologyPiEquiv_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_28.hex_58.Thm_GroundTheory_ProfCoh_mem_sIdelesSubmodule
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_f9.hex_80.Thm_GroundTheory_ProfCoh_orbitShapiroIso_hom
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.groupCohomologyPiEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.orbitShapiroIso_hom
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
section Generic
variable {k G : Type u} [CommRing k] [Monoid G]
def homToSubrep (A : Rep.{u} k G) (W : Submodule k A) (hW : ∀ g, W ≤ W.comap (A.ρ g))
    {B : Rep.{u} k G} (f : B ⟶ A) (hf : ∀ b, f.hom b ∈ W) : B ⟶ A.subrepresentation W hW :=
  Rep.ofHom ⟨LinearMap.codRestrict W f.hom.toLinearMap hf, fun g => LinearMap.ext fun b =>
    Subtype.ext (Rep.hom_comm_apply f g b)⟩
@[simp]
theorem homToSubrep_hom_apply (A : Rep.{u} k G) (W : Submodule k A)
    (hW : ∀ g, W ≤ W.comap (A.ρ g)) {B : Rep.{u} k G} (f : B ⟶ A) (hf : ∀ b, f.hom b ∈ W)
    (b : B) : ((homToSubrep A W hW f hf).hom b : A) = f.hom b :=
  rfl
end Generic
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))
variable (K L) in

noncomputable abbrev sIdeleRep : Rep ℤ Gal(L/K) :=
  (ideleRep K L).subrepresentation (sIdelesSubmodule K L S) (sIdelesSubmodule_stable K L S)
variable (K) in

abbrev SIndex : Type :=
  InfinitePlace K ⊕ ((S : Set (HeightOneSpectrum (𝓞 K))) ⊕ ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)
variable (L) in

noncomputable def sComp : SIndex K S → Rep ℤ Gal(L/K)
  | .inl v => Rep.of (infiniteUnitsAboveRep L v)
  | .inr (.inl v) => Rep.of (finiteUnitsAboveRep L v.1)
  | .inr (.inr v) => Rep.of (integerUnitsAboveRep L v.1)
def toSIdele (a : ↥(sIdelesSubmodule K L S)) :
    sIdeles (placesAbove L (S : Set (HeightOneSpectrum (𝓞 K)))) :=
  ⟨a.1.toMul, mem_sIdelesSubmodule.1 a.2⟩
noncomputable def sIntegerProj (v : ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) :
    sIdeleRep K L S ⟶ Rep.of (integerUnitsAboveRep L v.1) :=
  Rep.ofHom ⟨AddMonoidHom.toIntLinearMap
    { toFun := fun a w => Additive.ofMul (sIdelesIntegerPart _ (toSIdele S a) v w)
      map_zero' := by
        funext w
        change Additive.ofMul (sIdelesIntegerPart _ 1 v w) = 0
        rw [map_one]
        rfl
      map_add' := fun a b => by
        funext w
        change Additive.ofMul (sIdelesIntegerPart _ (toSIdele S a * toSIdele S b) v w) = _
        rw [map_mul]
        rfl },
    fun σ => LinearMap.ext fun a => by
      funext w
      change Additive.ofMul (sIdelesIntegerPart _ (σ • toSIdele S a) v w) = _
      have h := congrArg (fun p : SIdelesProduct L (S : Set (HeightOneSpectrum (𝓞 K))) => p.2.2 v)
        (sIdelesToProduct_smul _ σ (toSIdele S a))
      simp only [sIdelesToProduct_snd_snd] at h
      rw [h]
      rfl⟩
noncomputable def sProj : ∀ i : SIndex K S, sIdeleRep K L S ⟶ sComp L S i
  | .inl v => Rep.subtype _ _ _ ≫ infiniteProjAboveRep v
  | .inr (.inl v) => Rep.subtype _ _ _ ≫ finiteProjAboveRep v.1
  | .inr (.inr v) => sIntegerProj S v
omit [NumberField K] in
theorem mem_sIdeles_of_mem_standardOpenSubgroup {x : IdeleGroup L}
    (hx : x ∈ standardOpenSubgroup L) : x ∈ sIdeles (placesAbove L (S : Set (HeightOneSpectrum (𝓞 K)))) :=
  standardOpenSubgroup_le_sIdeles _ hx
omit [NumberField K] in
theorem infiniteEmbedAbove_mem_standardOpenSubgroup (v : InfinitePlace K)
    (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    infiniteEmbedAbove v y ∈ standardOpenSubgroup L := by
  refine (mem_standardOpenSubgroup L).2 fun w => ?_
  rw [← map_inv, coe_infiniteEmbedAbove_snd, coe_infiniteEmbedAbove_snd]
  exact ⟨(w.adicCompletionIntegers L).one_mem, (w.adicCompletionIntegers L).one_mem⟩
theorem finiteEmbedAbove_mem_sIdeles (v : (S : Set (HeightOneSpectrum (𝓞 K))))
    (y : (w : PlacesOver L v.1) → (w.1.adicCompletion L)ˣ) :
    finiteEmbedAbove v.1 y ∈ sIdeles (placesAbove L (S : Set (HeightOneSpectrum (𝓞 K)))) := by
  intro w hw
  have h : ¬ w.asIdeal.LiesOver v.1.asIdeal := fun h =>
    hw (by rw [mem_placesAbove, (below_eq_iff w v.1).2 h]; exact v.2)
  rw [ord_eq_zero_iff, ← map_inv, coe_finiteEmbedAbove_snd_of_not v.1 _ h,
    coe_finiteEmbedAbove_snd_of_not v.1 _ h]
  exact ⟨(w.adicCompletionIntegers L).one_mem, (w.adicCompletionIntegers L).one_mem⟩
noncomputable def integerEmbedAboveRep (v : HeightOneSpectrum (𝓞 K)) :
    Rep.of (integerUnitsAboveRep L v) ⟶ ideleRep K L :=
  Rep.ofHom ⟨AddMonoidHom.toIntLinearMap
    { toFun := fun z => Additive.ofMul (finiteEmbedAbove v (integerUnitsAboveIncl v
        fun w => (z w).toMul))
      map_zero' := by
        change Additive.ofMul (finiteEmbedAbove v (integerUnitsAboveIncl v 1)) = 0
        rw [map_one, map_one]
        rfl
      map_add' := fun y z => by
        change Additive.ofMul (finiteEmbedAbove v (integerUnitsAboveIncl v
          ((fun w => (y w).toMul) * fun w => (z w).toMul))) = _
        rw [map_mul, map_mul]
        rfl },
    fun σ => LinearMap.ext fun z => by
      change Additive.ofMul (finiteEmbedAbove v (integerUnitsAboveIncl v
        (σ • fun w => (z w).toMul))) = _
      rw [integerUnitsAboveIncl_smul, finiteEmbedAbove_smul]
      rfl⟩
noncomputable def sEmbInf (v : InfinitePlace K) : Rep.of (infiniteUnitsAboveRep L v) ⟶ sIdeleRep K L S :=
  homToSubrep _ _ _ (infiniteEmbedAboveRep v) fun _ =>
    mem_sIdeles_of_mem_standardOpenSubgroup S (infiniteEmbedAbove_mem_standardOpenSubgroup v _)
noncomputable def sEmbFin (v : (S : Set (HeightOneSpectrum (𝓞 K)))) :
    Rep.of (finiteUnitsAboveRep L v.1) ⟶ sIdeleRep K L S :=
  homToSubrep _ _ _ (finiteEmbedAboveRep v.1) fun _ => finiteEmbedAbove_mem_sIdeles S v _
noncomputable def sEmbInt (v : ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) :
    Rep.of (integerUnitsAboveRep L v.1) ⟶ sIdeleRep K L S :=
  homToSubrep _ _ _ (integerEmbedAboveRep v.1) fun _ =>
    mem_sIdeles_of_mem_standardOpenSubgroup S (finiteEmbedAbove_integerUnitsAboveIncl_mem v.1 _)
noncomputable def sEmb : ∀ i : SIndex K S, sComp L S i ⟶ sIdeleRep K L S
  | .inl v => sEmbInf S v
  | .inr (.inl v) => sEmbFin S v
  | .inr (.inr v) => sEmbInt S v
def productToFamily (p : SIdelesProduct L (S : Set (HeightOneSpectrum (𝓞 K)))) :
    ∀ i : SIndex K S, sComp L S i
  | .inl v => fun w => Additive.ofMul (p.1 v w)
  | .inr (.inl v) => fun w => Additive.ofMul (p.2.1 v w)
  | .inr (.inr v) => fun w => Additive.ofMul (p.2.2 v w)
noncomputable def integerInclRep (v : HeightOneSpectrum (𝓞 K)) :
    Rep.of (integerUnitsAboveRep L v) ⟶ Rep.of (finiteUnitsAboveRep L v) :=
  Rep.ofHom ⟨AddMonoidHom.toIntLinearMap
    { toFun := fun z w => Additive.ofMul (integerUnitsAboveIncl v (fun w => (z w).toMul) w)
      map_zero' := by
        funext w
        change Additive.ofMul (integerUnitsAboveIncl v 1 w) = 0
        rw [map_one]
        rfl
      map_add' := fun y z => by
        funext w
        change Additive.ofMul (integerUnitsAboveIncl v
          ((fun w => (y w).toMul) * fun w => (z w).toMul) w) = _
        rw [map_mul]
        rfl },
    fun σ => LinearMap.ext fun z => by
      funext w
      change Additive.ofMul (integerUnitsAboveIncl v (σ • fun w => (z w).toMul) w) = _
      rw [integerUnitsAboveIncl_smul]
      rfl⟩
instance mono_integerInclRep (v : HeightOneSpectrum (𝓞 K)) : Mono (integerInclRep (L := L) v) := by
  rw [Rep.mono_iff_injective]
  intro y z h
  have h' : integerUnitsAboveIncl v (fun w => (y w).toMul) =
      integerUnitsAboveIncl v (fun w => (z w).toMul) :=
    funext fun w => congrArg Additive.toMul (congrFun h w)
  have := integerUnitsAboveIncl_injective v h'
  funext w
  exact congrArg Additive.ofMul (congrFun this w)
end GroundTheory.ProfCoh


