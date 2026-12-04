-- Prove2me | Definitions.hex_63.hex_f2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Assembly
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Assembly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:05:27.787021+00:00
-- url     : https://prove2.me/theorems/63f2e174-83ce-5c42-ade2-4e940d4b358c
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Assembly.lean

import Mathlib
import Definitions.hex_84.hex_36.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
import Definitions.hex_e5.hex_c9.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsTrans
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
import Theorems.hex_ec.hex_10.Thm_GroundTheory_ProfCoh_GLevel_exists_ge
import Theorems.hex_2c.hex_f1.Thm_GroundTheory_ProfCoh_GLevel_exists_le
import Theorems.hex_16.hex_5c.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_of
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_28.hex_a3.Thm_GroundTheory_ProfCoh_exists_levelInfl_eq
import Theorems.hex_43.hex_e7.Thm_GroundTheory_ProfCoh_exists_levelTransition_eq_zero
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_ProfCoh_groupCohomologyPiEquiv_apply
import Theorems.hex_39.hex_7c.Thm_GroundTheory_ProfCoh_idelesCohomologyEquiv_apply
import Theorems.hex_e1.hex_5a.Thm_GroundTheory_ProfCoh_idelesCohomologyEquiv_symm_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_1f.hex_81.Thm_GroundTheory_ProfCoh_levelMap_hom_apply
import Theorems.hex_51.hex_cd.Thm_GroundTheory_ProfCoh_levelMor_hom_apply
import Theorems.hex_8c.hex_2c.Thm_GroundTheory_ProfCoh_levelTransition_comp_levelInfl
import Theorems.hex_1b.hex_ae.Thm_GroundTheory_ProfCoh_levelTransition_comp_levelTransition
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
open CategoryTheory NumberField GroundTheory.Global FiniteSubfield IdeleLimit DirectSum
noncomputable section
variable {K : FiniteSubfield} (n : ℕ)
abbrev levelTransitionG {p q : GLevel K} (h : p ≤ q) :
    cohomology (ideleRep K.1 p.1.1) n ⟶ cohomology (ideleRep K.1 q.1.1) n :=
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  levelTransition K p.1 q.1 n
theorem levelTransitionG_comp_levelInfl {p q : GLevel K} (h : p ≤ q) (y : cohomology (ideleRep K.1 p.1.1) n) :
    (levelInfl K q.1 n).hom ((levelTransitionG n h).hom y) = (levelInfl K p.1 n).hom y := by
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  exact congrArg (fun φ => φ.hom y) (levelTransition_comp_levelInfl (K := K) (F := p.1) (E := q.1) n)
theorem levelTransitionG_trans {p q r : GLevel K} (h₁ : p ≤ q) (h₂ : q ≤ r)
    (y : cohomology (ideleRep K.1 p.1.1) n) :
    (levelTransitionG n h₂).hom ((levelTransitionG n h₁).hom y) =
      (levelTransitionG n (h₁.trans h₂)).hom y := by
  haveI : Fact (p.1 ≤ q.1) := ⟨h₁⟩
  haveI : Fact (q.1 ≤ r.1) := ⟨h₂⟩
  haveI : Fact (p.1 ≤ r.1) := ⟨h₁.trans h₂⟩
  exact congrArg (fun φ => φ.hom y)
    (levelTransition_comp_levelTransition (K := K) (F := p.1) (E := q.1) (M := r.1) n)
variable (K) in

structure LevelDecomposition where

  L : Place K.1 → GLevel K → Type
  [grp : ∀ v p, AddCommGroup (L v p)]

  e : ∀ v (p : GLevel K), cohomology (placeRep p.1.1 v) n ≃+ L v p

  lt : ∀ v {p q : GLevel K}, p ≤ q → L v p →+ L v q

  compat : ∀ v {p q : GLevel K} (h : p ≤ q) (y : cohomology (ideleRep K.1 p.1.1) n),
    e v q ((cohomologyMap (placeProj v) n).hom ((levelTransitionG n h).hom y)) =
      lt v h (e v p ((cohomologyMap (placeProj v) n).hom y))
attribute [instance] LevelDecomposition.grp
structure LocalLimit {n : ℕ} (D : LevelDecomposition K n) where

  T : Place K.1 → Type
  [grp : ∀ v, AddCommGroup (T v)]

  infl : ∀ v (p : GLevel K), D.L v p →+ T v
  infl_compat : ∀ v {p q : GLevel K} (h : p ≤ q) (z : D.L v p), infl v q (D.lt v h z) = infl v p z
  exists_infl : ∀ v (t : T v), ∃ (p : GLevel K) (z : D.L v p), infl v p z = t
  exists_lt_eq_zero : ∀ v (p : GLevel K) (z : D.L v p), infl v p z = 0 →
    ∃ (q : GLevel K) (h : p ≤ q), D.lt v h z = 0
attribute [instance] LocalLimit.grp
variable {n} (D : LevelDecomposition K n) (T : LocalLimit D) (hn : 1 ≤ n)
include hn in

def levelSum (p : GLevel K) : cohomology (ideleRep K.1 p.1.1) n →+ ⨁ v : Place K.1, T.T v :=
  (DFinsupp.mapRange.addMonoidHom fun v => (T.infl v p).comp (D.e v p).toAddMonoidHom).comp
    (idelesCohomologyEquiv hn).symm.toAddMonoidHom
theorem levelSum_apply (p : GLevel K) (y : cohomology (ideleRep K.1 p.1.1) n) (v : Place K.1) :
    levelSum D T hn p y v = T.infl v p (D.e v p ((cohomologyMap (placeProj v) n).hom y)) := by
  change T.infl v p (D.e v p ((idelesCohomologyEquiv hn).symm y v)) = _
  rw [idelesCohomologyEquiv_symm_apply]
theorem levelSum_levelTransition {p q : GLevel K} (h : p ≤ q) (y : cohomology (ideleRep K.1 p.1.1) n) :
    levelSum D T hn q ((levelTransitionG n h).hom y) = levelSum D T hn p y := by
  ext v
  rw [levelSum_apply, levelSum_apply, D.compat, T.infl_compat]
theorem levelSum_eq_of_levelInfl_eq {p q : GLevel K} (y : cohomology (ideleRep K.1 p.1.1) n)
    (y' : cohomology (ideleRep K.1 q.1.1) n)
    (h : (levelInfl K p.1 n).hom y = (levelInfl K q.1 n).hom y') :
    levelSum D T hn p y = levelSum D T hn q y' := by
  obtain ⟨r, hpr, hqr⟩ := GLevel.exists_ge p q
  have hz : (levelInfl K r.1 n).hom
      ((levelTransitionG n hpr).hom y - (levelTransitionG n hqr).hom y') = 0 := by
    rw [map_sub, levelTransitionG_comp_levelInfl, levelTransitionG_comp_levelInfl, h, sub_self]
  obtain ⟨s, hrs, hs⟩ := exists_levelTransition_eq_zero n r _ hz
  have hs' : (levelTransitionG n hrs).hom
      ((levelTransitionG n hpr).hom y - (levelTransitionG n hqr).hom y') = 0 := hs
  rw [map_sub, sub_eq_zero] at hs'
  rw [← levelSum_levelTransition D T hn hpr, ← levelSum_levelTransition D T hn hrs, hs',
    levelSum_levelTransition, levelSum_levelTransition]
def pick (x : cohomology (limitRep K) n) : Σ p : GLevel K, cohomology (ideleRep K.1 p.1.1) n :=
  ⟨(exists_levelInfl_eq n x).choose, (exists_levelInfl_eq n x).choose_spec.choose⟩
theorem levelInfl_pick (x : cohomology (limitRep K) n) :
    (levelInfl K (pick x).1.1 n).hom (pick x).2 = x :=
  (exists_levelInfl_eq n x).choose_spec.choose_spec
def limitCohomologyFun (x : cohomology (limitRep K) n) : ⨁ v : Place K.1, T.T v :=
  levelSum D T hn (pick x).1 (pick x).2
theorem limitCohomologyFun_eq (p : GLevel K) (y : cohomology (ideleRep K.1 p.1.1) n)
    (x : cohomology (limitRep K) n) (h : (levelInfl K p.1 n).hom y = x) :
    limitCohomologyFun D T hn x = levelSum D T hn p y :=
  levelSum_eq_of_levelInfl_eq D T hn (pick x).2 y ((levelInfl_pick x).trans h.symm)
set_option maxHeartbeats 4000000 in
theorem limitCohomologyFun_add (x₁ x₂ : cohomology (limitRep K) n) :
    limitCohomologyFun D T hn (x₁ + x₂) = limitCohomologyFun D T hn x₁ + limitCohomologyFun D T hn x₂ := by
  obtain ⟨p₁, y₁, rfl⟩ := exists_levelInfl_eq n x₁
  obtain ⟨p₂, y₂, rfl⟩ := exists_levelInfl_eq n x₂
  obtain ⟨r, h1r, h2r⟩ := GLevel.exists_ge p₁ p₂
  have hsum : (levelInfl K r.1 n).hom ((levelTransitionG n h1r).hom y₁ +
      (levelTransitionG n h2r).hom y₂) = (levelInfl K p₁.1 n).hom y₁ + (levelInfl K p₂.1 n).hom y₂ := by
    rw [map_add, levelTransitionG_comp_levelInfl, levelTransitionG_comp_levelInfl]
  rw [limitCohomologyFun_eq D T hn p₁ y₁ _ rfl, limitCohomologyFun_eq D T hn p₂ y₂ _ rfl,
    limitCohomologyFun_eq D T hn r _ _ hsum, map_add, levelSum_levelTransition, levelSum_levelTransition]
def limitCohomologyHom : cohomology (limitRep K) n →+ ⨁ v : Place K.1, T.T v :=
  AddMonoidHom.mk' (limitCohomologyFun D T hn) (limitCohomologyFun_add D T hn)
theorem limitCohomologyHom_levelInfl (p : GLevel K) (y : cohomology (ideleRep K.1 p.1.1) n) :
    limitCohomologyHom D T hn ((levelInfl K p.1 n).hom y) = levelSum D T hn p y :=
  limitCohomologyFun_eq D T hn p y _ rfl
theorem eq_zero_of_forall_placeProj {n : ℕ} (hn : 1 ≤ n) (p : GLevel K) (y : cohomology (ideleRep K.1 p.1.1) n)
    (h : ∀ v : Place K.1, (cohomologyMap (placeProj v) n).hom y = 0) : y = 0 := by
  apply (idelesCohomologyEquiv hn).symm.injective
  rw [map_zero]
  ext v
  rw [idelesCohomologyEquiv_symm_apply, h v]
  rfl
theorem limitCohomologyHom_injective : Function.Injective (limitCohomologyHom D T hn) := by
  classical
  refine (injective_iff_map_eq_zero (limitCohomologyHom D T hn)).2 fun x hx => ?_
  obtain ⟨p, y, rfl⟩ := exists_levelInfl_eq n x
  rw [limitCohomologyHom_levelInfl] at hx
  have hv : ∀ v, T.infl v p (D.e v p ((cohomologyMap (placeProj v) n).hom y)) = 0 := fun v => by
    have := congrArg (fun ζ : ⨁ v : Place K.1, T.T v => ζ v) hx
    rw [levelSum_apply] at this
    exact this
  choose q hpq hq using fun v => T.exists_lt_eq_zero v p _ (hv v)
  obtain ⟨r, hr⟩ := Finset.exists_le (insert p (((idelesCohomologyEquiv hn).symm y).support.image q))
  have hpr : p ≤ r := hr _ (Finset.mem_insert_self _ _)
  have hzero : (levelTransitionG n hpr).hom y = 0 := by
    refine eq_zero_of_forall_placeProj hn r _ fun v => (D.e v r).injective ?_
    rw [map_zero]
    by_cases hvS : v ∈ ((idelesCohomologyEquiv hn).symm y).support
    · have hqr : q v ≤ r := hr _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hvS))
      rw [← levelTransitionG_trans n (hpq v) hqr, D.compat, D.compat, hq v, map_zero]
    · have h0 : (cohomologyMap (placeProj v) n).hom y = 0 := by
        rw [← idelesCohomologyEquiv_symm_apply hn]
        exact DFinsupp.notMem_support_iff.1 hvS
      rw [D.compat, h0, map_zero, map_zero]
  rw [← levelTransitionG_comp_levelInfl n hpr, hzero, map_zero]
theorem limitCohomologyHom_surjective : Function.Surjective (limitCohomologyHom D T hn) := by
  classical
  intro ζ
  choose p z hz using fun v => T.exists_infl v (ζ v)
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (GLevel K))
  obtain ⟨r, hr⟩ := Finset.exists_le (insert p₀ (ζ.support.image p))
  have hpr : ∀ v ∈ ζ.support, p v ≤ r := fun v hv =>
    hr _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
  let ξ : ⨁ v : Place K.1, cohomology (placeRep r.1.1 v) n :=
    DFinsupp.mk ζ.support fun v => (D.e v.1 r).symm (D.lt v.1 (hpr v.1 v.2) (z v.1))
  refine ⟨(levelInfl K r.1 n).hom (idelesCohomologyEquiv hn ξ), ?_⟩
  rw [limitCohomologyHom_levelInfl]
  ext v
  rw [levelSum_apply, ← idelesCohomologyEquiv_symm_apply hn, AddEquiv.symm_apply_apply]
  by_cases hv : v ∈ ζ.support
  · have : ξ v = (D.e v r).symm (D.lt v (hpr v hv) (z v)) := by
      simp only [ξ, DFinsupp.mk_apply, dif_pos hv]
    rw [this, AddEquiv.apply_symm_apply, T.infl_compat, hz]
  · have : ξ v = 0 := by
      simp only [ξ, DFinsupp.mk_apply, dif_neg hv]
    rw [this, map_zero, map_zero, DFinsupp.notMem_support_iff.1 hv]
def limitCohomologyEquiv : cohomology (limitRep K) n ≃+ ⨁ v : Place K.1, T.T v :=
  AddEquiv.ofBijective (limitCohomologyHom D T hn)
    ⟨limitCohomologyHom_injective D T hn, limitCohomologyHom_surjective D T hn⟩
end
end GroundTheory.ProfCoh


