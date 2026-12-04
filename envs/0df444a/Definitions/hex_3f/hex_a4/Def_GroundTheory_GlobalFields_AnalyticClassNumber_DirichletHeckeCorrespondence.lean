-- Prove2me | Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
-- name    : GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:07:28.782953+00:00
-- url     : https://prove2.me/theorems/3fa4f706-3b14-560d-a0fe-d7483272eab6
-- title:
--   Dirichlet Hecke Correspondence
-- statement:
--   Definitions and structural lemmas for Dirichlet Hecke Correspondence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeCorrespondence.lean

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_5c.hex_b1.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_apply
import Theorems.hex_02.hex_39.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_symm_apply
import Theorems.hex_95.hex_a8.Thm_GroundTheory_Global_Cyclotomic_val_unitsPadicEquiv_apply
import Theorems.hex_c6.hex_86.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_apply
import Theorems.hex_54.hex_ef.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_uniformizer
import Theorems.hex_99.hex_ba.Thm_GroundTheory_Global_DirichletHecke_coe_unitsMod
import Theorems.hex_4f.hex_64.Thm_GroundTheory_Global_DirichletHecke_heckeCharacter_apply
import Theorems.hex_a8.hex_fc.Thm_GroundTheory_Global_DirichletHecke_proj_unitPart_inv_uniformizer
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_53.hex_31.Thm_GroundTheory_Global_IdeleMap_continuousIdeleMap_apply
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
import Theorems.hex_41.hex_89.Thm_GroundTheory_Global_RationalSymbol_mem_positiveRealFactor_iff_exists
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Global_RationalSymbol_prime_placeOf
import Theorems.hex_eb.hex_4b.Thm_GroundTheory_Global_RationalSymbol_quotientPositiveRealFactorEquiv_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_85.hex_b5.Thm_GroundTheory_Global_divisorSum_bot
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_13.hex_f0.Thm_GroundTheory_Global_idealDivisors_bot
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_1c.hex_5a.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_castHom_proj
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_5d.hex_15.Thm_GroundTheory_LocalField_coe_integerEquivOfVle
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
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
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_symm_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.val_unitsPadicEquiv_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleMap.continuousIdeleMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RationalSymbol.coe_primeRat
attribute [local simp] GroundTheory.Global.RationalSymbol.quotientPositiveRealFactorEquiv_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.divisorSum_bot
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.idealDivisors_bot
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerEquivOfVle
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Level
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
abbrev frobClass (v : HeightOneSpectrum (𝓞 ℚ)) : IdeleClassGroup ℚ :=
  IdeleClassGroup.mk ℚ (finiteEmbedding v (uniformizer v))
theorem exists_frobClass (b : (ZMod N)ˣ) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), ¬ prime v ∣ N ∧ (prime v : ZMod N) = b := by
  obtain ⟨p, -, hp, hpb⟩ := Nat.forall_exists_prime_gt_and_eq_mod b.isUnit 0
  refine ⟨placeOf (⟨p, hp⟩ : Nat.Primes), fun hdvd ↦ ?_, by
    rw [prime_placeOf (⟨p, hp⟩ : Nat.Primes)]; exact hpb⟩
  rw [prime_placeOf (⟨p, hp⟩ : Nat.Primes)] at hdvd
  have hu : IsUnit (p : ZMod N) := hpb ▸ b.isUnit
  rw [ZMod.isUnit_iff_coprime] at hu
  exact (Nat.Prime.coprime_iff_not_dvd hp).1 hu hdvd
theorem heckeCharacter_injective :
    Function.Injective (heckeCharacter : DirichletCharacter ℂ N → HeckeCharacter ℚ) := by
  intro χ ψ h
  refine MulChar.ext fun b ↦ ?_
  obtain ⟨v, hv, hvb⟩ := exists_frobClass b
  have := congrArg (fun ω : HeckeCharacter ℚ ↦ (ω (frobClass v) : ℂ)) h
  simp only [frobClass, coe_heckeCharacter_uniformizer _ hv] at this
  rw [← hvb]
  exact this
theorem unitsMap_unitsMod {M : ℕ} [NeZero M] (h : N ∣ M) (w : ℤ̂ˣ) :
    ZMod.unitsMap h (unitsMod M w) = unitsMod N w :=
  Units.ext (ProfiniteInteger.castHom_proj (m := modulus N) (n := modulus M) h (w : ℤ̂))
theorem heckeCharacter_changeLevel {M : ℕ} [NeZero M] (h : N ∣ M) :
    heckeCharacter (DirichletCharacter.changeLevel h χ) = heckeCharacter χ := by
  ext x
  rw [coe_heckeCharacter_apply, coe_heckeCharacter_apply, ← coe_unitsMod, ← coe_unitsMod,
    ← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom,
    MonoidHom.comp_apply, unitsMap_unitsMod]
theorem heckeCharacter_primitiveCharacter :
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    heckeCharacter χ.primitiveCharacter = heckeCharacter χ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
  exact (heckeCharacter_changeLevel _ _).symm
theorem heckeCharacter_pow_card : heckeCharacter χ ^ Fintype.card (ZMod N)ˣ = 1 := by
  ext x
  rw [ContinuousMonoidHom.pow_apply, heckeCharacter_apply, galoisCharacter, MonoidHom.comp_apply,
    ← map_pow, pow_card_eq_one, map_one]
  rfl
theorem isOfFinOrder_heckeCharacter : IsOfFinOrder (heckeCharacter χ) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, Fintype.card_pos, heckeCharacter_pow_card χ⟩
end Level
theorem eq_of_heckeCharacter_eq {N M : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
    {ψ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (h : heckeCharacter χ = heckeCharacter ψ) : N = M ∧ HEq χ ψ := by
  have hNM : (DirichletCharacter.changeLevel (Nat.dvd_mul_right N M) χ) =
      DirichletCharacter.changeLevel (Nat.dvd_mul_left M N) ψ :=
    heckeCharacter_injective (by rw [heckeCharacter_changeLevel, heckeCharacter_changeLevel, h])
  have h1 : N ∣ M := by
    have hf := χ.factorsThrough_gcd ψ hNM
    have := χ.conductor_dvd_of_mem_conductorSet hf
    rw [hχ] at this
    exact this.trans (Nat.gcd_dvd_right N M)
  have h2 : M ∣ N := by
    have hMN : DirichletCharacter.changeLevel (Nat.dvd_mul_right M N) ψ =
        DirichletCharacter.changeLevel (Nat.dvd_mul_left N M) χ :=
      heckeCharacter_injective (by rw [heckeCharacter_changeLevel, heckeCharacter_changeLevel, h])
    have hf := ψ.factorsThrough_gcd χ hMN
    have := ψ.conductor_dvd_of_mem_conductorSet hf
    rw [hψ] at this
    exact this.trans (Nat.gcd_dvd_right M N)
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨rfl, heq_of_eq (heckeCharacter_injective h)⟩
theorem eq_one_of_mem_positiveRealFactor {ω : HeckeCharacter ℚ} (hω : IsOfFinOrder ω)
    {x : IdeleClassGroup ℚ} (hx : x ∈ positiveRealFactor) : ω x = 1 := by
  obtain ⟨r, rfl⟩ := (mem_positiveRealFactor_iff_exists x).1 hx
  have hn : 0 < orderOf ω := hω.orderOf_pos
  have hr : 0 < ((r : ℝˣ) : ℝ) := (Units.mem_posSubgroup _).1 r.2
  have hr0 : 0 < ((r : ℝˣ) : ℝ) ^ ((orderOf ω : ℝ)⁻¹) := Real.rpow_pos_of_pos hr _
  let r' : Units.posSubgroup ℝ := ⟨Units.mk0 _ hr0.ne', (Units.mem_posSubgroup _).2 hr0⟩
  have hr' : r' ^ orderOf ω = r := Subtype.ext (Units.ext (by
    simp only [r', SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact Real.rpow_inv_natCast_pow hr.le hn.ne'))
  have h : RationalIdeles.ideleClassGroupEquiv.symm (r, 1) =
      RationalIdeles.ideleClassGroupEquiv.symm (r', 1) ^ orderOf ω := by
    rw [← map_pow, Prod.pow_mk, one_pow, hr']
  rw [h, map_pow, ← ContinuousMonoidHom.pow_apply, pow_orderOf_eq_one]
  rfl
def unitSection : ℤ̂ˣ →* IdeleClassGroup ℚ :=
  RationalIdeles.ideleClassGroupEquiv.symm.toMulEquiv.toMonoidHom.comp
    ((MonoidHom.inr _ _).comp unitsPadicHomeomorph.symm.toMulEquiv.toMonoidHom)
theorem unitSection_apply (w : ℤ̂ˣ) :
    unitSection w = RationalIdeles.ideleClassGroupEquiv.symm (1, unitsPadicHomeomorph.symm w) :=
  rfl
theorem continuous_unitSection : Continuous unitSection := by
  have h : (unitSection : ℤ̂ˣ → IdeleClassGroup ℚ) =
      fun w ↦ RationalIdeles.ideleClassGroupEquiv.symm (1, unitsPadicHomeomorph.symm w) :=
    funext unitSection_apply
  rw [h]
  exact RationalIdeles.ideleClassGroupEquiv.symm.continuous.comp
    (continuous_const.prodMk unitsPadicHomeomorph.symm.continuous)
theorem mul_inv_unitSection_mem (x : IdeleClassGroup ℚ) :
    x * (unitSection (unitPart x))⁻¹ ∈ positiveRealFactor := by
  rw [mem_positiveRealFactor_iff, map_mul, map_inv, unitSection_apply,
    ContinuousMulEquiv.apply_symm_apply, unitPart_eq, ContinuousMulEquiv.symm_apply_apply]
  exact mul_inv_cancel _
theorem apply_eq_unitSection {ω : HeckeCharacter ℚ} (hω : IsOfFinOrder ω) (x : IdeleClassGroup ℚ) :
    ω x = ω (unitSection (unitPart x)) := by
  have h := eq_one_of_mem_positiveRealFactor hω (mul_inv_unitSection_mem x)
  rwa [map_mul, map_inv, mul_inv_eq_one] at h
theorem isOpen_ker_of_pow_eq_one {G : Type*} [TopologicalSpace G] [Group G] (φ : G →* Circle)
    (hφ : Continuous φ) {n : ℕ} (hn : 0 < n) (hpow : ∀ g, φ g ^ n = 1) :
    IsOpen (φ.ker : Set G) := by
  have hF : {z : Circle | z ^ n = 1 ∧ z ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.preimage Circle.coe_injective.injOn
      (Finset.finite_toSet (Polynomial.nthRoots n (1 : ℂ)).toFinset)) fun z hz ↦ ?_
    have h := congrArg (fun w : Circle ↦ (w : ℂ)) hz.1
    simp only [Circle.coe_one] at h
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots hn).2 h
  have h : (φ.ker : Set G) = φ ⁻¹' {z : Circle | z ^ n = 1 ∧ z ≠ 1}ᶜ := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_and, not_not]
    exact ⟨fun h _ ↦ h, fun h ↦ h (hpow g)⟩
  rw [h]
  exact hF.isClosed.isOpen_compl.preimage hφ
theorem exists_proj_eq_mem {z₀ : ℤ̂} {t : Set ℤ̂} (ht : t ∈ 𝓝 z₀) :
    ∃ M : ℕ+, ∀ z : ℤ̂, ProfiniteInteger.proj M z = ProfiniteInteger.proj M z₀ → z ∈ t := by
  rw [nhds_subtype, Filter.mem_comap] at ht
  obtain ⟨s, hs, hst⟩ := ht
  rw [nhds_pi, Filter.mem_pi] at hs
  obtain ⟨I, hI, u, hu, hIu⟩ := hs
  refine ⟨⟨∏ n ∈ hI.toFinset, (n : ℕ), Finset.prod_pos fun n _ ↦ n.pos⟩,
    fun z hz ↦ hst (hIu fun n hn ↦ ?_)⟩
  have hdvd : (n : ℕ) ∣ ∏ m ∈ hI.toFinset, (m : ℕ) := Finset.dvd_prod_of_mem _ (hI.mem_toFinset.2 hn)
  have h1 := ProfiniteInteger.castHom_proj (m := n)
    (n := ⟨∏ n ∈ hI.toFinset, (n : ℕ), Finset.prod_pos fun n _ ↦ n.pos⟩) hdvd z
  have h2 := ProfiniteInteger.castHom_proj (m := n)
    (n := ⟨∏ n ∈ hI.toFinset, (n : ℕ), Finset.prod_pos fun n _ ↦ n.pos⟩) hdvd z₀
  rw [hz, h2] at h1
  have h3 : (z : ∀ k : ℕ+, ZMod k) n = (z₀ : ∀ k : ℕ+, ZMod k) n := by
    rw [← ProfiniteInteger.proj_apply, ← ProfiniteInteger.proj_apply, h1]
  show (z : ∀ k : ℕ+, ZMod k) n ∈ u n
  rw [h3]
  exact mem_of_mem_nhds (hu n)
theorem exists_forall_proj_eq_one_mem {H : Subgroup ℤ̂ˣ} (hH : IsOpen (H : Set ℤ̂ˣ)) :
    ∃ M : ℕ+, ∀ w : ℤ̂ˣ, ProfiniteInteger.proj M (w : ℤ̂) = 1 → w ∈ H := by
  have h1 : (H : Set ℤ̂ˣ) ∈ 𝓝 (1 : ℤ̂ˣ) := hH.mem_nhds H.one_mem
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap, Filter.mem_comap] at h1
  obtain ⟨t, ht, hsub⟩ := h1
  rw [map_one, Prod.one_eq_mk, nhds_prod_eq, Filter.mem_prod_iff] at ht
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := ht
  have ht2' : (MulOpposite.op ⁻¹' t2 : Set ℤ̂) ∈ 𝓝 (1 : ℤ̂) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds (by rwa [MulOpposite.op_one])
  obtain ⟨M1, hM1⟩ := exists_proj_eq_mem ht1
  obtain ⟨M2, hM2⟩ := exists_proj_eq_mem ht2'
  have hd1 : (M1 : ℕ) ∣ ((M1 * M2 : ℕ+) : ℕ) := by rw [PNat.mul_coe]; exact dvd_mul_right _ _
  have hd2 : (M2 : ℕ) ∣ ((M1 * M2 : ℕ+) : ℕ) := by rw [PNat.mul_coe]; exact dvd_mul_left _ _
  refine ⟨M1 * M2, fun w hw ↦ hsub (ht12 ⟨?_, ?_⟩)⟩
  · show (w : ℤ̂) ∈ t1
    refine hM1 _ ?_
    rw [map_one, ← ProfiniteInteger.castHom_proj hd1, hw, map_one]
  · show (((w⁻¹ : ℤ̂ˣ) : ℤ̂)) ∈ MulOpposite.op ⁻¹' t2
    refine hM2 _ ?_
    have hinv : ProfiniteInteger.proj (M1 * M2) ((w⁻¹ : ℤ̂ˣ) : ℤ̂) = 1 := by
      have := congrArg (ProfiniteInteger.proj (M1 * M2)) (Units.inv_mul w)
      rwa [map_mul, hw, mul_one, map_one] at this
    rw [map_one, ← ProfiniteInteger.castHom_proj hd2, hinv, map_one]
theorem exists_heckeCharacter_eq {ω : HeckeCharacter ℚ} (hω : IsOfFinOrder ω) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N), χ.IsPrimitive ∧ heckeCharacter χ = ω := by
  let φ : ℤ̂ˣ →* Circle := (ω : IdeleClassGroup ℚ →* Circle).comp unitSection
  have hφc : Continuous φ := ω.continuous.comp continuous_unitSection
  have hn : 0 < orderOf ω := hω.orderOf_pos
  have hpow : ∀ w, φ w ^ orderOf ω = 1 := fun w ↦ by
    change ω (unitSection w) ^ orderOf ω = 1
    rw [← ContinuousMonoidHom.pow_apply, pow_orderOf_eq_one]
    rfl
  obtain ⟨M, hM⟩ := exists_forall_proj_eq_one_mem (isOpen_ker_of_pow_eq_one φ hφc hn hpow)
  have : NeZero (M : ℕ) := ⟨M.ne_zero⟩
  have hsurj : Function.Surjective (unitsMod (M : ℕ)) := fun b ↦ by
    obtain ⟨v, hv, hvb⟩ := exists_frobClass b
    exact ⟨(unitPart (frobClass v))⁻¹, Units.ext (by
      rw [coe_unitsMod, proj_unitPart_inv_uniformizer hv, hvb])⟩
  let ρ : ℤ̂ˣ →* ℂˣ := Circle.toUnits.comp φ⁻¹
  have hker : (unitsMod (M : ℕ)).ker ≤ ρ.ker := fun w hw ↦ by
    have hw' : w ∈ φ.ker := hM w (congrArg Units.val hw)
    rw [MonoidHom.mem_ker] at hw' ⊢
    simp only [ρ, MonoidHom.comp_apply, MonoidHom.inv_apply, hw', inv_one, map_one]
  let E : (ZMod (M : ℕ))ˣ →* ℂˣ := (unitsMod (M : ℕ)).liftOfSurjective hsurj ⟨ρ, hker⟩
  have hE : ∀ w, E (unitsMod (M : ℕ) w) = ρ w := fun w ↦
    (unitsMod (M : ℕ)).liftOfRightInverse_comp_apply _ _ ⟨ρ, hker⟩ w
  let χ : DirichletCharacter ℂ (M : ℕ) := MulChar.ofUnitHom E
  have hχω : heckeCharacter χ = ω := by
    ext x
    rw [coe_heckeCharacter_apply, ← coe_unitsMod, MulChar.ofUnitHom_coe, hE, apply_eq_unitSection hω x]
    simp only [ρ, MonoidHom.comp_apply, MonoidHom.inv_apply, map_inv, Circle.toUnits_apply,
      Units.val_mk0, inv_inv, φ]
    rfl
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact ⟨χ.conductor, this, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive,
    (heckeCharacter_primitiveCharacter χ).trans hχω⟩
def PrimitiveDirichletCharacter : Type :=
  Σ N : ℕ+, {χ : DirichletCharacter ℂ N // χ.IsPrimitive}
def toFiniteOrder (χ : PrimitiveDirichletCharacter) : {ω : HeckeCharacter ℚ // IsOfFinOrder ω} :=
  ⟨heckeCharacter χ.2.1, isOfFinOrder_heckeCharacter χ.2.1⟩
theorem bijective_toFiniteOrder : Function.Bijective toFiniteOrder := by
  constructor
  · rintro ⟨N, χ, hχ⟩ ⟨M, ψ, hψ⟩ h
    have h' : heckeCharacter χ = heckeCharacter ψ := congrArg Subtype.val h
    obtain ⟨hNM, hχψ⟩ := eq_of_heckeCharacter_eq hχ hψ h'
    obtain rfl : N = M := PNat.coe_injective hNM
    obtain rfl := eq_of_heq hχψ
    rfl
  · rintro ⟨ω, hω⟩
    obtain ⟨N, hN, χ, hχ, h⟩ := exists_heckeCharacter_eq hω
    exact ⟨⟨⟨N, Nat.pos_of_ne_zero hN.out⟩, χ, hχ⟩, Subtype.ext h⟩
def finiteOrderEquiv : PrimitiveDirichletCharacter ≃ {ω : HeckeCharacter ℚ // IsOfFinOrder ω} :=
  Equiv.ofBijective toFiniteOrder bijective_toFiniteOrder
end DirichletHecke
end
end GroundTheory.Global


