-- Prove2me | solution 1 for GroundTheory.ProfCoh.finite_cohomology_of_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:46:51.186954+00:00
-- url     : https://prove2.me/submissions/348741f5-5376-4bfb-85a3-d0cc84d6080d

import Mathlib
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_8a.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Trivial
import Theorems.hex_4d.hex_39.Thm_GroundTheory_ProfCoh_zmod_lift_zmultiplesHom_injective
import Theorems.hex_91.hex_6b.Thm_GroundTheory_ProfCoh_natCard_rootsOfUnity_of_ne_zero
import Theorems.hex_99.hex_70.Thm_GroundTheory_Brauer_BrauerGroup_baseChange_mk
import Theorems.hex_2c.hex_10.Thm_GroundTheory_Brauer_CrossedProduct_basis_apply
import Theorems.hex_29.hex_77.Thm_GroundTheory_Brauer_CrossedProduct_toMatrix_incl
import Theorems.hex_1b.hex_d4.Thm_GroundTheory_Brauer_CrossedProduct_toMatrix_u
import Theorems.hex_b6.hex_bc.Thm_GroundTheory_Brauer_H2mul_coe_relBrauerEquiv
import Theorems.hex_f8.hex_e4.Thm_GroundTheory_Brauer_H2mul_coe_toRelBrauer
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Brauer_H2mul_mulEquivH2_mk
import Theorems.hex_55.hex_65.Thm_GroundTheory_Brauer_H2mul_toBrauerHom_apply
import Theorems.hex_ff.hex_04.Thm_GroundTheory_Brauer_H2mul_toBrauer_mk
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_da.hex_84.Thm_GroundTheory_Brauer_baseChangeTensor_tmul
import Theorems.hex_80.hex_f2.Thm_GroundTheory_Brauer_degree_baseChangeCSA
import Theorems.hex_4f.hex_ed.Thm_GroundTheory_Brauer_degree_matrixCSA
import Theorems.hex_ed.hex_42.Thm_GroundTheory_Brauer_degree_tensorCSA
import Theorems.hex_b9.hex_1b.Thm_GroundTheory_Brauer_galUnitsRestrictScalars_hom_apply
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_35.hex_75.Thm_GroundTheory_GroupCoh_finite_of_exact
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_df.hex_ab.Thm_GroundTheory_ProfCoh_QZDual_addCharEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_7e.hex_b3.Thm_GroundTheory_ProfCoh_QZ_addCharEquiv_apply
import Theorems.hex_43.hex_1d.Thm_GroundTheory_ProfCoh_QZ_evalHom_apply
import Theorems.hex_82.hex_33.Thm_GroundTheory_ProfCoh_brauerInvEquiv_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_72.hex_78.Thm_GroundTheory_ProfCoh_coe_galTowerKerEquiv_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8e.hex_a0.Thm_GroundTheory_ProfCoh_coe_torsNRep_apply
import Theorems.hex_a7.hex_27.Thm_GroundTheory_ProfCoh_coe_unitsOfLE_hom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_19.hex_ca.Thm_GroundTheory_ProfCoh_evalCharacterEquiv_apply
import Theorems.hex_62.hex_86.Thm_GroundTheory_ProfCoh_finite_cohomology_rootsOfUnity_open
import Theorems.hex_28.hex_af.Thm_GroundTheory_ProfCoh_finite_of_exact
import Theorems.hex_e3.hex_36.Thm_GroundTheory_ProfCoh_galUnitsResScalars_hom_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_ad.hex_3b.Thm_GroundTheory_ProfCoh_modNRep_mk
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_f3.hex_67.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_of_subsingleton
import Theorems.hex_24.hex_ab.Thm_GroundTheory_ProfCoh_toCartierDualCartierDual_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_30.hex_1e.Thm_GroundTheory_ProfCoh_unitsResHom_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_67.hex_3b.Thm_GroundTheory_ProfCoh_unitsTowerHom_hom_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
noncomputable section
namespace GroundTheory.ProfCoh.TrivialCoker
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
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

theorem cokerShortComplex_shortExact (hi : Function.Injective i.hom) :
    (cokerShortComplex i).ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)),
      ShortComplex.moduleCat_exact_iff]
    intro b hb
    change Submodule.Quotient.mk (p := LinearMap.range i.hom.toLinearMap) b = 0 at hb
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
    exact ⟨a, ha⟩
  mono_f := (Rep.mono_iff_injective _).2 hi
  epi_g := (Rep.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

end Coker
end GroundTheory.ProfCoh.TrivialCoker
end
open GroundTheory.ProfCoh.TrivialCoker
attribute [local simp] GroundTheory.Brauer.BrauerGroup.baseChange_mk
attribute [local simp] GroundTheory.Brauer.CrossedProduct.basis_apply
attribute [local simp] GroundTheory.Brauer.CrossedProduct.toMatrix_incl
attribute [local simp] GroundTheory.Brauer.CrossedProduct.toMatrix_u
attribute [local simp] GroundTheory.Brauer.H2mul.coe_relBrauerEquiv
attribute [local simp] GroundTheory.Brauer.H2mul.coe_toRelBrauer
attribute [local simp] GroundTheory.Brauer.H2mul.mulEquivH2_mk
attribute [local simp] GroundTheory.Brauer.H2mul.toBrauerHom_apply
attribute [local simp] GroundTheory.Brauer.H2mul.toBrauer_mk
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.baseChangeTensor_tmul
attribute [local simp] GroundTheory.Brauer.degree_baseChangeCSA
attribute [local simp] GroundTheory.Brauer.degree_matrixCSA
attribute [local simp] GroundTheory.Brauer.degree_tensorCSA
attribute [local simp] GroundTheory.Brauer.galUnitsRestrictScalars_hom_apply
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
attribute [local simp] GroundTheory.ProfCoh.QZ.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.evalHom_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.brauerInvEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.cartierDualZModIso_hom
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galTowerKerEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_torsNRep_apply
attribute [local simp] GroundTheory.ProfCoh.coe_unitsOfLE_hom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.evalCharacterEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.galUnitsResScalars_hom_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.modNRep_mk
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsTowerHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
attribute [local instance 2000] Rep.hV2
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
variable {n : ℕ} (hn : (n : K) ≠ 0)
include hn
namespace GroundTheory.ProfCoh
theorem _root_.solution (V : OpenSubgroup Gal(Ksep/K))
    (hV : ∀ σ ∈ V, ∀ ζ : Ksep, ζ ^ n = 1 → σ ζ = ζ) :
    ∀ (A : Rep (ULift.{0} ℤ) (V : Subgroup Gal(Ksep/K))) [IsDiscreteRep A] [Finite A],
      (∀ (g : (V : Subgroup Gal(Ksep/K))) (a : A), A.ρ g a = a) → (∀ a : A, n • a = 0) →
      ∀ r ≤ 2, Finite (cohomology A r) := by
  have hn0 : n ≠ 0 := fun h0 => hn (by simp [h0])
  intro A
  induction hN : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ N ih =>
  intro _ _ htriv hA r hr
  by_cases hsub : Subsingleton A
  · have := subsingleton_cohomology_of_subsingleton A r
    exact Finite.of_subsingleton
  obtain ⟨a, ha⟩ : ∃ a : A, a ≠ 0 := by
    rw [not_subsingleton_iff_nontrivial] at hsub
    exact exists_ne 0

  have hdn : addOrderOf a ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (hA a)
  have hd0 : addOrderOf a ≠ 0 := fun h0 => hn0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hdn))
  have hd1 : addOrderOf a ≠ 1 := fun h1 => ha (by rw [← one_nsmul a, ← h1, addOrderOf_nsmul_eq_zero])
  set d := addOrderOf a with hd
  set p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  have : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ d := Nat.minFac_dvd d
  set b := (d / p) • a
  have hpb : p • b = 0 := by
    rw [smul_smul, Nat.mul_div_cancel' hpd, hd, addOrderOf_nsmul_eq_zero]
  have hb : b ≠ 0 := by
    intro hb0
    have h1 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd) hp.pos)
      (addOrderOf_dvd_of_nsmul_eq_zero hb0)
    exact absurd h1 (not_le.2 (Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hp.one_lt))
  have hpn : p ∣ n := hpd.trans hdn
  have hpK : (p : K) ≠ 0 := fun h0 => hn (by
    obtain ⟨c, hc⟩ := hpn
    rw [hc, Nat.cast_mul, h0, zero_mul])

  have hcard := natCard_rootsOfUnity_of_ne_zero K Ksep hpK
  have : Finite (rootsOfUnity p Ksep) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  have : Nontrivial (rootsOfUnity p Ksep) := Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; exact hp.one_lt)
  obtain ⟨ζ, hζ⟩ := exists_ne (1 : rootsOfUnity p Ksep)
  have hζ0 : Additive.ofMul ζ ≠ 0 := hζ
  have hζp : p • Additive.ofMul ζ = 0 := by
    have h := pow_card_eq_one' (G := rootsOfUnity p Ksep) (x := ζ)
    rw [hcard] at h
    rw [← ofMul_pow, h]
    rfl
  let j : ZMod p →+ Additive (rootsOfUnity p Ksep) :=
    ZMod.lift p ⟨zmultiplesHom _ (Additive.ofMul ζ), by simp [hζp]⟩
  have hj : Function.Bijective j :=
    (zmod_lift_zmultiplesHom_injective hζ0 hζp).bijective_of_nat_card_le (by
      rw [Nat.card_zmod, Nat.card_congr Additive.ofMul.symm, hcard])
  let e : ZMod p ≃+ Additive (rootsOfUnity p Ksep) := AddEquiv.ofBijective j hj
  let i : ZMod p →+ A := ZMod.lift p ⟨zmultiplesHom A b, by simp [hpb]⟩
  have hi : Function.Injective i := zmod_lift_zmultiplesHom_injective hb hpb

  have hfix : ∀ (σ : (V : Subgroup Gal(Ksep/K))) (x : Additive (rootsOfUnity p Ksep)),
      (Rep.res (V : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep p)).ρ σ x = x := by
    intro σ x
    refine congrArg Additive.ofMul (Subtype.ext (Units.ext ?_))
    refine hV σ σ.2 _ ?_
    obtain ⟨c, hc⟩ := hpn
    have hxp : (((Additive.toMul x : rootsOfUnity p Ksep) : Ksepˣ) : Ksep) ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity p _).1 (Additive.toMul x).2, Units.val_one]
    rw [hc, pow_mul, hxp, one_pow]
  let ι : Rep.res (V : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep p) ⟶ A :=
    Rep.ofHom ⟨(uliftIntLinearEquivAddHom (Rep.res (V : Subgroup Gal(Ksep/K)).subtype
      (galRootsOfUnity.{0} K Ksep p)) A).symm (i.comp e.symm.toAddMonoidHom), fun σ => LinearMap.ext fun x => by
      change i (e.symm ((Rep.res (V : Subgroup Gal(Ksep/K)).subtype
        (galRootsOfUnity.{0} K Ksep p)).ρ σ x)) = A.ρ σ (i (e.symm x))
      rw [hfix, htriv]⟩
  have hι : Function.Injective ι.hom := fun x y h => e.symm.injective (hi h)
  let S := cokerShortComplex ι
  have hS : S.ShortExact := cokerShortComplex_shortExact ι hι
  have : IsDiscreteRep S.X₁ :=
    inferInstanceAs (IsDiscreteRep (Rep.res (V : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep p)))
  have : IsDiscreteRep S.X₂ := (inferInstance : IsDiscreteRep A)
  have : Finite S.X₂ := (inferInstance : Finite A)
  have : IsDiscreteRep S.X₃ := isDiscreteRep_quotient _ _ _
  have hsurj : Function.Surjective S.g.hom := Submodule.mkQ_surjective _
  have : Finite S.X₃ := Finite.of_surjective _ hsurj
  have htrivQ : ∀ (g : (V : Subgroup Gal(Ksep/K))) (q : S.X₃), S.X₃.ρ g q = q := by
    intro g q
    obtain ⟨a', rfl⟩ := hsurj q
    exact (Rep.hom_comm_apply S.g g a').symm.trans (congrArg S.g.hom (htriv g a'))
  have hQ : ∀ q : S.X₃, n • q = 0 := by
    intro q
    obtain ⟨a', rfl⟩ := hsurj q
    rw [← map_nsmul]
    exact (congrArg S.g.hom (hA a')).trans (map_zero _)
  have hlt : Nat.card S.X₃ < N := by
    rw [← hN]
    have := Fintype.ofFinite S.X₃
    have := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_surjective_not_injective _ hsurj fun hinj => hb ?_
    have h0 : S.g.hom (ι.hom (e 1)) = 0 :=
      congrArg (fun φ => φ.hom (e 1)) S.zero
    have h1 : ι.hom (e 1) = b := by
      change i (e.symm (e 1)) = b
      rw [AddEquiv.symm_apply_apply, show (1 : ZMod p) = ((1 : ℤ) : ZMod p) from Int.cast_one.symm,
        ZMod.lift_coe]
      exact one_zsmul b
    rw [← h1]
    exact hinj (h0.trans (map_zero _).symm)
  have h3 : Finite (cohomology S.X₃ r) := ih _ hlt S.X₃ rfl htrivQ hQ r hr
  have h1 : Finite (cohomology S.X₁ r) := finite_cohomology_rootsOfUnity_open K Ksep hpK V r hr
  exact finite_of_exact (cohomologyMap S.f r).hom.toAddMonoidHom (cohomologyMap S.g r).hom.toAddMonoidHom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (cohomology_exact₂ hS r))
end GroundTheory.ProfCoh
