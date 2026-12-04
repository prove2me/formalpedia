-- Prove2me | Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:13.718795+00:00
-- url     : https://prove2.me/theorems/43749c63-3d24-5757-bc3b-b3b40d50538f
-- title:
--   Local Transition
-- statement:
--   Definitions and structural lemmas for Local Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LocalTransition.lean

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_e4.hex_07.Thm_GroundTheory_Global_IdeleClassLimit_coe_coe_kerEquiv
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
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
import Theorems.hex_16.hex_5c.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_of
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_ProfCoh_groupCohomologyPiEquiv_apply
import Theorems.hex_39.hex_7c.Thm_GroundTheory_ProfCoh_idelesCohomologyEquiv_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_1f.hex_81.Thm_GroundTheory_ProfCoh_levelMap_hom_apply
import Theorems.hex_51.hex_cd.Thm_GroundTheory_ProfCoh_levelMor_hom_apply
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassLimit.coe_coe_kerEquiv
attribute [local simp] GroundTheory.Global.IdeleClassLimit.lift_of
attribute [local simp] GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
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
attribute [local simp] GroundTheory.ProfCoh.IdeleLimit.toClassLimit_of
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.groupCohomologyPiEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.idelesCohomologyEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.levelMap_hom_apply
attribute [local simp] GroundTheory.ProfCoh.levelMor_hom_apply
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
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange FiniteSubfield IdeleLimit SemiLocal
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
section Finite
variable {v : HeightOneSpectrum (𝓞 K.1)} (w : PlacesOver F.1 v) (w' : PlacesOver E.1 v)
  [hw : w'.1.asIdeal.LiesOver w.1.asIdeal]
theorem algebraMap_levelRestrict_integers (σ : E.1 ≃ₐ[K.1] E.1) (x : 𝓞 F.1) :
    algebraMap (𝓞 F.1) (𝓞 E.1) (levelRestrict K F E σ • x) = σ • algebraMap (𝓞 F.1) (𝓞 E.1) x :=
  RingOfIntegers.ext (coe_levelRestrict_apply σ (x : F.1))
include hw in

theorem levelRestrict_mem_stabilizer {σ : E.1 ≃ₐ[K.1] E.1}
    (hσ : σ ∈ MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1.asIdeal) :
    levelRestrict K F E σ ∈ MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1.asIdeal := by
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  have hover : w.1.asIdeal = w'.1.asIdeal.comap (algebraMap (𝓞 F.1) (𝓞 E.1)) := hw.over
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hover, Ideal.mem_comap, Ideal.mem_comap,
    ← map_inv, algebraMap_levelRestrict_integers, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ]
variable {w w'} in

def decompRestrict :
    MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1.asIdeal →*
      MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1.asIdeal where
  toFun σ := ⟨levelRestrict K F E σ, levelRestrict_mem_stabilizer w w' σ.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' σ τ := Subtype.ext (map_mul _ _ _)
@[simp]
theorem coe_decompRestrict (σ : MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1.asIdeal) :
    ((decompRestrict (w := w) σ : MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1.asIdeal) :
      F.1 ≃ₐ[K.1] F.1) = levelRestrict K F E σ :=
  rfl
theorem completionMap_decomposition_smul (σ : MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1.asIdeal)
    (a : w.1.adicCompletion F.1) :
    completionMap w.1 w'.1 (decompRestrict (w := w) σ • a) = σ • completionMap w.1 w'.1 a := by
  have h1 := MulAction.mem_stabilizer_iff.1 (decompRestrict (w := w) σ).2
  have h2 := MulAction.mem_stabilizer_iff.1 σ.2
  have := (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F.1) (K := F.1) w.1).equalizer
    ((continuous_completionMap w.1 w'.1).comp (continuous_adicCompletionRingHomOf _ h1))
    ((continuous_adicCompletionRingHomOf _ h2).comp (continuous_completionMap w.1 w'.1))
    (funext fun x => by
      simp only [Function.comp_apply]
      rw [adicCompletionRingHomOf_algebraMap, completionMap_algebraMap, completionMap_algebraMap]
      simp only [IsScalarTower.algebraMap_apply F.1 E.1 (w'.1.adicCompletion E.1)]
      rw [adicCompletionRingHomOf_algebraMap, coe_decompRestrict, coe_levelRestrict_apply])
  exact congrFun this a
variable {w w'} in

def completionUnitsRep :
    Rep.res (decompRestrict (w := w) (w' := w'))
        (Rep.ofMulDistribMulAction (MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1.asIdeal)
          (w.1.adicCompletion F.1)ˣ) ⟶
      Rep.ofMulDistribMulAction (MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1.asIdeal)
        (w'.1.adicCompletion E.1)ˣ :=
  Rep.ofHom ⟨(MonoidHom.toAdditive
      (Units.map (completionMap w.1 w'.1 : w.1.adicCompletion F.1 →* w'.1.adicCompletion E.1))).toIntLinearMap,
    fun σ => LinearMap.ext fun a => congrArg Additive.ofMul (Units.ext
      (completionMap_decomposition_smul w w' σ
        (Additive.toMul (α := (w.1.adicCompletion F.1)ˣ) a : w.1.adicCompletion F.1)))⟩
@[simp]
theorem completionUnitsRep_hom_apply (a : Additive (w.1.adicCompletion F.1)ˣ) :
    ((Additive.toMul (α := (w'.1.adicCompletion E.1)ˣ) ((completionUnitsRep (w := w) (w' := w')).hom a) :
      (w'.1.adicCompletion E.1)ˣ) : w'.1.adicCompletion E.1) =
      completionMap w.1 w'.1 (Additive.toMul (α := (w.1.adicCompletion F.1)ˣ) a : w.1.adicCompletion F.1) :=
  rfl
variable (K F E) in

def localTransition (n : ℕ) :
    cohomology (Rep.ofMulDistribMulAction (MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1.asIdeal)
        (w.1.adicCompletion F.1)ˣ) n ⟶
      cohomology (Rep.ofMulDistribMulAction (MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1.asIdeal)
        (w'.1.adicCompletion E.1)ˣ) n :=
  cohomologyMapAlong decompRestrict continuous_of_discreteTopology completionUnitsRep n
end Finite
section Infinite
variable {v : InfinitePlace K.1} (w : v.placesOver F.1) (w' : v.placesOver E.1) [hw : w'.1.LiesOver w.1]
include hw in

theorem levelRestrict_mem_stabilizer_infinite {σ : E.1 ≃ₐ[K.1] E.1}
    (hσ : σ ∈ MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1) :
    levelRestrict K F E σ ∈ MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1 := by
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  have hover : w'.1.comap (algebraMap F.1 E.1) = w.1 := InfinitePlace.LiesOver.comap_eq w'.1 w.1
  have key : ∀ y : E.1, w'.1 (σ.symm y) = w'.1 y := fun y => by
    conv_rhs => rw [← hσ]
    rfl
  rw [← hover]
  refine InfinitePlace.ext _ _ fun x => ?_
  rw [InfinitePlace.smul_apply, InfinitePlace.comap_apply, InfinitePlace.comap_apply]
  have h1 : (levelRestrict K F E σ).symm x = levelRestrict K F E σ⁻¹ x := by
    rw [map_inv]
    rfl
  rw [h1, coe_levelRestrict_apply]
  exact key _
variable {w w'} in

def infDecompRestrict :
    MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1 →* MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1 where
  toFun σ := ⟨levelRestrict K F E σ, levelRestrict_mem_stabilizer_infinite w w' σ.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' σ τ := Subtype.ext (map_mul _ _ _)
@[simp]
theorem coe_infDecompRestrict (σ : MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1) :
    ((infDecompRestrict (w := w) σ : MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1) :
      F.1 ≃ₐ[K.1] F.1) = levelRestrict K F E σ :=
  rfl
theorem infCompletionMap_decomposition_smul (σ : MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1)
    (a : w.1.Completion) :
    NumberField.LiesOver.completionMap (infDecompRestrict (w := w) σ • a) =
      σ • NumberField.LiesOver.completionMap (v := w.1) (w := w'.1) a := by
  have := (InfinitePlace.Completion.denseRange_coe w.1).equalizer
    ((NumberField.LiesOver.continuous_completionMap (v := w.1) (w := w'.1)).comp
      (continuous_completionRingHomOf (infDecompRestrict (w := w) σ).2))
    ((continuous_completionRingHomOf σ.2).comp
      (NumberField.LiesOver.continuous_completionMap (v := w.1) (w := w'.1)))
    (funext fun y => by
      simp only [Function.comp_apply]
      rw [completionRingHomOf_coe, NumberField.LiesOver.completionMap_coe,
        NumberField.LiesOver.completionMap_coe, completionRingHomOf_coe]
      refine congrArg (fun z : WithAbs (w'.1 : InfinitePlace E.1).1 => (z : w'.1.Completion))
        (WithAbs.ofAbs_injective _ ?_)
      rw [ofAbs_withAbsMapOf, WithAbs.ofAbs_algebraMap, WithAbs.ofAbs_algebraMap, ofAbs_withAbsMapOf,
        coe_infDecompRestrict, coe_levelRestrict_apply])
  exact congrFun this a
variable {w w'} in

def infCompletionUnitsRep :
    Rep.res (infDecompRestrict (w := w) (w' := w'))
        (Rep.ofMulDistribMulAction (MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1) (w.1.Completion)ˣ) ⟶
      Rep.ofMulDistribMulAction (MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1) (w'.1.Completion)ˣ :=
  Rep.ofHom ⟨(MonoidHom.toAdditive (Units.map (NumberField.LiesOver.completionMap (v := w.1)
      (w := w'.1) : w.1.Completion →* w'.1.Completion))).toIntLinearMap,
    fun σ => LinearMap.ext fun a => congrArg Additive.ofMul (Units.ext
      (infCompletionMap_decomposition_smul w w' σ
        (Additive.toMul (α := (w.1.Completion)ˣ) a : w.1.Completion)))⟩
variable (K F E) in

def infLocalTransition (n : ℕ) :
    cohomology (Rep.ofMulDistribMulAction (MulAction.stabilizer (F.1 ≃ₐ[K.1] F.1) w.1)
        (w.1.Completion)ˣ) n ⟶
      cohomology (Rep.ofMulDistribMulAction (MulAction.stabilizer (E.1 ≃ₐ[K.1] E.1) w'.1)
        (w'.1.Completion)ˣ) n :=
  cohomologyMapAlong infDecompRestrict continuous_of_discreteTopology infCompletionUnitsRep n
end Infinite
end
end GroundTheory.ProfCoh


