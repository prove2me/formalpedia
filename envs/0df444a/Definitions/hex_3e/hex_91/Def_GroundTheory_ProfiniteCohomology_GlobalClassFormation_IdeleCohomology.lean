-- Prove2me | Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T17:26:00.055288+00:00
-- url     : https://prove2.me/theorems/3e912555-7a39-5d3d-bf63-a66455dfe5d4
-- title:
--   Idele Cohomology
-- statement:
--   Definitions and structural lemmas for Idele Cohomology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology.lean

import Mathlib
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
import Definitions.hex_f8.hex_59.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Decompose
import Definitions.hex_25.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Ramified
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ad.hex_77.Def_GroundTheory_GlobalFields_KummerTheory_SplittingInfinite
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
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
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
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
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_c6.hex_50.Thm_GroundTheory_ProfCoh_eq_sum_cohomologyMap_of_pi
import Theorems.hex_1d.hex_6c.Thm_GroundTheory_ProfCoh_exists_sIdeles_cohomology_eq
import Theorems.hex_bc.hex_05.Thm_GroundTheory_ProfCoh_finiteEmbedAboveRep_comp_finiteProjAboveRep
import Theorems.hex_f0.hex_69.Thm_GroundTheory_ProfCoh_finiteEmbedAboveRep_comp_finiteProjAboveRep_of_ne
import Theorems.hex_5a.hex_a7.Thm_GroundTheory_ProfCoh_finiteEmbedAboveRep_comp_infiniteProjAboveRep
import Theorems.hex_44.hex_ea.Thm_GroundTheory_ProfCoh_finite_setOf_ramified
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_ProfCoh_groupCohomologyPiEquiv_apply
import Theorems.hex_76.hex_ca.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_finiteProjAboveRep
import Theorems.hex_4e.hex_bd.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_infiniteProjAboveRep
import Theorems.hex_3c.hex_07.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_infiniteProjAboveRep_of_ne
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_46.hex_7f.Thm_GroundTheory_ProfCoh_isZero_cohomology_integerUnitsAboveRep
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_f9.hex_80.Thm_GroundTheory_ProfCoh_orbitShapiroIso_hom
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_dd.hex_09.Thm_GroundTheory_ProfCoh_sEmb_comp_sProj
import Theorems.hex_1f.hex_6c.Thm_GroundTheory_ProfCoh_sEmb_comp_sProj_of_ne
import Theorems.hex_3a.hex_4f.Thm_GroundTheory_ProfCoh_sProj_bijective
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
  GroundTheory.Global.SemiLocal DirectSum
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in

abbrev Place : Type := InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)
variable (L) in

noncomputable def placeRep : Place K → Rep ℤ Gal(L/K)
  | .inl v => Rep.of (infiniteUnitsAboveRep L v)
  | .inr v => Rep.of (finiteUnitsAboveRep L v)
noncomputable def placeEmbed : ∀ v : Place K, placeRep L v ⟶ ideleRep K L
  | .inl v => infiniteEmbedAboveRep v
  | .inr v => finiteEmbedAboveRep v
noncomputable def placeProj : ∀ v : Place K, ideleRep K L ⟶ placeRep L v
  | .inl v => infiniteProjAboveRep v
  | .inr v => finiteProjAboveRep v
theorem placeEmbed_comp_placeProj (v : Place K) : placeEmbed (L := L) v ≫ placeProj v = 𝟙 _ := by
  rcases v with v | v
  · exact infiniteEmbedAboveRep_comp_infiniteProjAboveRep v
  · exact finiteEmbedAboveRep_comp_finiteProjAboveRep v
theorem placeEmbed_comp_placeProj_of_ne {v v' : Place K} (h : v ≠ v') :
    placeEmbed (L := L) v ≫ placeProj v' = 0 := by
  rcases v with v | v <;> rcases v' with v' | v'
  · exact infiniteEmbedAboveRep_comp_infiniteProjAboveRep_of_ne fun e => h (by rw [e])
  · exact infiniteEmbedAboveRep_comp_finiteProjAboveRep v v'
  · exact finiteEmbedAboveRep_comp_infiniteProjAboveRep v' v
  · exact finiteEmbedAboveRep_comp_finiteProjAboveRep_of_ne fun e => h (by rw [e])
variable (L) in
open Classical in

noncomputable def idelesCohomologySum (n : ℕ) :
    (⨁ v : Place K, cohomology (placeRep L v) n) →+ cohomology (ideleRep K L) n :=
  DirectSum.toAddMonoid fun v => (cohomologyMap (placeEmbed v) n).hom.toAddMonoidHom
open Classical in
theorem idelesCohomologySum_of (n : ℕ) (v : Place K) (x : cohomology (placeRep L v) n) :
    idelesCohomologySum L n (DirectSum.of (fun v => cohomology (placeRep L v) n) v x) =
      (cohomologyMap (placeEmbed v) n).hom x := by
  unfold idelesCohomologySum
  exact DirectSum.toAddMonoid_of (β := fun v => cohomology (placeRep L v) n) _ v x
open Classical in

theorem placeProj_idelesCohomologySum (n : ℕ) (ξ : ⨁ v : Place K, cohomology (placeRep L v) n)
    (v : Place K) : (cohomologyMap (placeProj v) n).hom (idelesCohomologySum L n ξ) = ξ v := by
  classical
  induction ξ using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
  | of u x =>
    rw [idelesCohomologySum_of, ← ModuleCat.comp_apply, ← cohomologyMap_comp]
    by_cases h : u = v
    · subst h
      rw [placeEmbed_comp_placeProj, cohomologyMap_id, DirectSum.of_eq_same]
      rfl
    · rw [placeEmbed_comp_placeProj_of_ne h, cohomologyMap_zero]
      simp only [DirectSum.of_apply, dif_neg h]
      rfl
  | add ξ η hξ hη => rw [map_add, map_add, hξ, hη, DirectSum.add_apply]
theorem idelesCohomologySum_injective (n : ℕ) :
    Function.Injective (idelesCohomologySum (K := K) L n) := by
  intro ξ η h
  ext v
  rw [← placeProj_idelesCohomologySum n ξ v, ← placeProj_idelesCohomologySum n η v, h]
variable (K L) in

noncomputable def ramifiedBelow : Finset (HeightOneSpectrum (𝓞 K)) :=
  ((finite_setOf_ramified K L).image (AdeleBaseChange.below K)).toFinset
theorem ramificationIdx_eq_one_of_not_mem {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ ramifiedBelow K L) (w : PlacesOver L v) :
    w.1.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  by_contra h
  exact hv (by
    rw [ramifiedBelow, Set.Finite.mem_toFinset]
    exact ⟨w.1, h, (AdeleBaseChange.below_eq_iff w.1 v).2 w.2⟩)
variable [IsGalois K L]
theorem isZero_cohomology_sComp (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ramifiedBelow K L ⊆ S) {n : ℕ} (hn : 1 ≤ n) (v : ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) :
    IsZero (cohomology (sComp L S (.inr (.inr v))) n) := by
  obtain ⟨w⟩ := nonempty_placesOver L v.1
  exact isZero_cohomology_integerUnitsAboveRep v.1 w
    (ramificationIdx_eq_one_of_not_mem (fun h => v.2 (hS h)) w) hn
def sIndexMain (S : Finset (HeightOneSpectrum (𝓞 K))) :
    InfinitePlace K ⊕ (S : Set (HeightOneSpectrum (𝓞 K))) ↪ SIndex K S :=
  ⟨Sum.map id Sum.inl, Sum.map_injective.2 ⟨fun _ _ h => h, Sum.inl_injective⟩⟩
omit [IsGalois K L] in
open Classical in
theorem subtype_sEmbInf (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (v : InfinitePlace K)
    (z : cohomology (Rep.of (infiniteUnitsAboveRep L v)) n) :
    (cohomologyMap (Rep.subtype _ _ (sIdelesSubmodule_stable K L S)) n).hom
        ((cohomologyMap (sEmbInf S v) n).hom z) =
      idelesCohomologySum L n (DirectSum.of (fun v => cohomology (placeRep L v) n) (.inl v) z) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ z)
    (cohomologyMap_comp (sEmbInf S v) (Rep.subtype _ _ (sIdelesSubmodule_stable K L S)) n)).symm.trans
    (idelesCohomologySum_of n (.inl v) z).symm
omit [IsGalois K L] in
open Classical in
theorem subtype_sEmbFin (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    (v : (S : Set (HeightOneSpectrum (𝓞 K))))
    (z : cohomology (Rep.of (finiteUnitsAboveRep L v.1)) n) :
    (cohomologyMap (Rep.subtype _ _ (sIdelesSubmodule_stable K L S)) n).hom
        ((cohomologyMap (sEmbFin S v) n).hom z) =
      idelesCohomologySum L n (DirectSum.of (fun v => cohomology (placeRep L v) n) (.inr v.1) z) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ z)
    (cohomologyMap_comp (sEmbFin S v) (Rep.subtype _ _ (sIdelesSubmodule_stable K L S)) n)).symm.trans
    (idelesCohomologySum_of n (.inr v.1) z).symm
open Classical in

theorem idelesCohomologySum_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (idelesCohomologySum (K := K) L n) := by
  intro x
  obtain ⟨S, hS, y, rfl⟩ := exists_sIdeles_cohomology_eq K L n (ramifiedBelow K L) x
  have hy := eq_sum_cohomologyMap_of_pi (sProj S) (sProj_bijective S) (sEmb S) (sEmb_comp_sProj S)
    (sEmb_comp_sProj_of_ne S) (Finset.univ.map (sIndexMain S)) n (fun i hi => by
      rcases i with v | v | v
      · exact absurd (Finset.mem_map.2 ⟨Sum.inl v, Finset.mem_univ _, rfl⟩) hi
      · exact absurd (Finset.mem_map.2 ⟨Sum.inr v, Finset.mem_univ _, rfl⟩) hi
      · exact isZero_cohomology_sComp S hS hn v) y
  refine ⟨(∑ v : InfinitePlace K, DirectSum.of (fun v => cohomology (placeRep L v) n) (Sum.inl v)
      ((cohomologyMap (sProj (L := L) S (Sum.inl v)) n).hom y :
        cohomology (Rep.of (infiniteUnitsAboveRep L v)) n)) +
    ∑ v : (S : Set (HeightOneSpectrum (𝓞 K))),
      DirectSum.of (fun v => cohomology (placeRep L v) n) (Sum.inr v.1)
      ((cohomologyMap (sProj (L := L) S (Sum.inr (Sum.inl v))) n).hom y :
        cohomology (Rep.of (finiteUnitsAboveRep L v.1)) n), ?_⟩
  rw [map_add, map_sum, map_sum]
  conv_rhs => rw [hy, map_sum, Finset.sum_map, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    exact (subtype_sEmbInf S n v _).symm
  · refine Finset.sum_congr rfl fun v _ => ?_
    exact (subtype_sEmbFin S n v _).symm
noncomputable def idelesCohomologyEquiv {n : ℕ} (hn : 1 ≤ n) :
    (⨁ v : Place K, cohomology (placeRep L v) n) ≃+ cohomology (ideleRep K L) n :=
  AddEquiv.ofBijective (idelesCohomologySum L n)
    ⟨idelesCohomologySum_injective n, idelesCohomologySum_surjective hn⟩
variable (L) in

noncomputable def chosenPlace : ∀ v : Place K,
    match v with
    | .inl v => v.placesOver L
    | .inr v => PlacesOver L v
  | .inl v => Classical.choice (InfinitePlace.nonempty_placesOver L v)
  | .inr v => Classical.choice (nonempty_placesOver L v)
variable (L) in

noncomputable def localCohomology (n : ℕ) : Place K → ModuleCat ℤ
  | .inl v => cohomology (Rep.ofMulDistribMulAction
      (MulAction.stabilizer Gal(L/K) (chosenPlace L (.inl v)).1)
      ((chosenPlace L (.inl v)).1.Completion)ˣ) n
  | .inr v => cohomology (Rep.ofMulDistribMulAction
      (MulAction.stabilizer Gal(L/K) (chosenPlace L (.inr v)).1.asIdeal)
      ((chosenPlace L (.inr v)).1.adicCompletion L)ˣ) n
noncomputable def placeShapiro (n : ℕ) :
    ∀ v : Place K, cohomology (placeRep L v) n ≃+ localCohomology L n v
  | .inl v => (infiniteShapiroIso v (chosenPlace L (.inl v)) n).toLinearEquiv.toAddEquiv
  | .inr v => (finiteShapiroIso v (chosenPlace L (.inr v)) n).toLinearEquiv.toAddEquiv
noncomputable def idelesCohomologyLocalEquiv {n : ℕ} (hn : 1 ≤ n) :
    cohomology (ideleRep K L) n ≃+ ⨁ v : Place K, localCohomology L n v :=
  (idelesCohomologyEquiv hn).symm.trans (DFinsupp.mapRange.addEquiv (placeShapiro n))
end GroundTheory.ProfCoh


