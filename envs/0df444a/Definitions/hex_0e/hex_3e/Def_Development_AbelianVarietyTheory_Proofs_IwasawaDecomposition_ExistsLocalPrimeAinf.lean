-- Prove2me | Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:52:52.12339+00:00
-- url     : https://prove2.me/theorems/0e3ee0da-dac2-534b-9860-82a00a85aa83
-- title:
--   Exists Local Prime Ainf
-- statement:
--   Definitions and structural lemmas for Exists Local Prime Ainf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalPrimeAinf.lean

import Mathlib
import Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_17.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapAinfInvPrimeBdRPlusInjectiveStatement
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffGaloisTilt
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjective
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsData
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLawsStatement
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement
import Definitions.hex_ed.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConcretePeriodDatumPadicFiniteExtensionStatement
import Definitions.hex_fb.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusSimpleRootsSectionUniqueEquivariantStatement
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLiftStatement
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_f2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLawsStatement
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddValuationNormalised
import Definitions.hex_53.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPowStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_51.hex_e7.Thm_DeRhamGeneratorAlgebra_Bridge_zD_eq_alg
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_e7.hex_22.Thm_GlobalTheory_MemLoc_BdRField_exists_isEps
import Theorems.hex_48.hex_b5.Thm_GlobalTheory_MemLoc_CrisMap_exists_isEps
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_MemLoc_CrisUnique_exists_isEps
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_MemLoc_FilLaws_exists_isEps
import Theorems.hex_38.hex_34.Thm_GlobalTheory_MemLoc_Model_core_isEps
import Theorems.hex_a0.hex_4c.Thm_GlobalTheory_MemLoc_Model_exists_isEps
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_MemLoc_PhiImage_alg_tower
import Theorems.hex_f1.hex_8b.Thm_GlobalTheory_MemLoc_ULaws_iota_aB
import Theorems.hex_b0.hex_29.Thm_GlobalTheory_MemLoc_ainf_isDomain_and_injective
import Theorems.hex_c4.hex_0f.Thm_GlobalTheory_MemLoc_coeff_galois_tilt
import Theorems.hex_79.hex_ab.Thm_GlobalTheory_MemLoc_core_isEps
import Theorems.hex_a6.hex_0e.Thm_GlobalTheory_MemLoc_eps_coeff
import Theorems.hex_3e.hex_f9.Thm_GlobalTheory_MemLoc_exists_addValuation_normalised
import Theorems.hex_d8.hex_75.Thm_GlobalTheory_MemLoc_frob_laws
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_MemLoc_thetaD_props
import Theorems.hex_55.hex_b9.Thm_GlobalTheory_MemLoc_theta_eq_zero_iff_xi_dvd
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_RingIface_aB_eq_alg
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_RingIface_sigA_coeff
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_49.hex_51.Thm_GlobalTheory_RingIface_zD_eq_alg
import Theorems.hex_07.hex_58.Thm_GlobalTheory_T_acris_logTeichmuller_unique_galois_frobenius_bdR
import Theorems.hex_0e.hex_1b.Thm_GlobalTheory_T_algebraMap_ainfInvPrime_bdRPlus_injective
import Theorems.hex_29.hex_0e.Thm_GlobalTheory_T_bdRPlus_filtration_eq_fontaineXi_pow
import Theorems.hex_46.hex_3f.Thm_GlobalTheory_T_bdRPlus_isDomain_bdR_isField
import Theorems.hex_73.hex_17.Thm_GlobalTheory_T_bdRPlus_simple_roots_section_unique_equivariant
import Theorems.hex_85.hex_af.Thm_GlobalTheory_T_bdR_filtration_laws
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_T_exists_concretePeriodDatum_padicFiniteExtension
import Theorems.hex_a2.hex_88.Thm_GlobalTheory_T_localPeriodRingsData_unramified_laws
import Theorems.hex_07.hex_59.Thm_GlobalTheory_T_rootOfUnity_prime_to_teichmuller_lift
import Theorems.hex_7c.hex_85.Thm_P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_8f.hex_37.Thm_P2M_FrobeniusComplexOne_Bridge_RingBasics__C_one_6ba192f7a3c9
import Theorems.hex_d5.hex_ed.Thm_P2M_FrobeniusMulComplex_Bridge_RingBasics__C_mul_4ba57f474127
import Theorems.hex_61.hex_4c.Thm_P2M_FrobeniusTiltMul_Bridge_RingBasics__F_mul_abae509d5d1b
import Theorems.hex_98.hex_a5.Thm_P2M_FrobeniusTiltOne_Bridge_RingBasics__F_one_e4ceeab537eb
import Theorems.hex_66.hex_aa.Thm_P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_7b.hex_e4.Thm_P2M_GlobalTheory_RingBasics__C_mul_9367b373af8b
import Theorems.hex_e7.hex_d1.Thm_P2M_GlobalTheory_RingBasics__C_one_5c042d22c20c
import Theorems.hex_78.hex_a0.Thm_P2M_GlobalTheory_RingBasics__F_mul_190536e81fac
import Theorems.hex_84.hex_a5.Thm_P2M_GlobalTheory_RingBasics__F_one_34abc0347d99
import Theorems.hex_b0.hex_70.Thm_P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
import Theorems.hex_b2.hex_45.Thm_P2M_NormGaloisComplex_Bridge_RingBasics_norm__C_83b385740da8
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
import Theorems.hex_8a.hex_9c.Thm_SigmaCoeffA_Bridge_sigA_coeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MemLoc.PrimeEx
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
section General
variable {G : Type} [Group G]
def actRing {B : Type} [CommRing B] (s : G → B →+* B) (hm : ∀ g h x, s (g * h) x = s g (s h x))
    (h1 : ∀ x, s 1 x = x) : G →* (B ≃+* B) where
  toFun g :=
    { toFun := s g
      invFun := s g⁻¹
      left_inv := fun x => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun x => by rw [← hm, mul_inv_cancel, h1]
      map_mul' := map_mul (s g)
      map_add' := map_add (s g) }
  map_one' := RingEquiv.ext h1
  map_mul' g h := RingEquiv.ext (hm g h)
def actAlg {F B : Type} [CommRing F] [CommRing B] [Algebra F B] (s : G → B →+* B)
    (hm : ∀ g h x, s (g * h) x = s g (s h x)) (h1 : ∀ x, s 1 x = x)
    (hc : ∀ g c, s g (algebraMap F B c) = algebraMap F B c) : G →* (B ≃ₐ[F] B) where
  toFun g := { actRing s hm h1 g with commutes' := hc g }
  map_one' := AlgEquiv.ext h1
  map_mul' g h := AlgEquiv.ext (hm g h)
end General
variable {l : ℕ} [Fact l.Prime]
theorem alg_tower (a : Per.Ainf l) : algebraMap (Per.Ainf l) (Per.Acris l) a =
    algebraMap (Per.Acris0 l) (Per.Acris l) (algebraMap (Per.Ainf l) (Per.Acris0 l) a) := GlobalTheory.RingIface.tower l a
theorem dR_inj : Function.Injective (algebraMap (Per.BdRp l) (Per.BdR l)) := (GlobalTheory.T.bdRPlus_isDomain_bdR_isField l).2.1
theorem ev_zero (y : Per.BdRp l) : y ∈ Per.FilP l 0 := by
  obtain ⟨e, he⟩ := BdRField.exists_isEps l
  exact ((GlobalTheory.T.bdRPlus_filtration_eq_fontaineXi_pow l e he).1 0 y).2 (by rw [pow_zero]; exact one_dvd y)
theorem iota_aB (C : Core l) (a : Per.Ainf l) :
    C.ι (Per.aB l a) = algebraMap (Per.BdRp l) (Per.BdR l) (aDp l a) := by
  have h := C.ι_j (algebraMap (Per.Ainf l) (Per.Acris l) a)
  have h' : C.j (algebraMap (Per.Ainf l) (Per.Acris l) a) = aDp l a := by
    rw [alg_tower, C.j_cris.on0]; rfl
  rw [h', ← GlobalTheory.RingIface.aB_eq_alg] at h
  exact h
theorem aB_inj (C : Core l) : Function.Injective (Per.aB l) := by
  intro a b h
  have h1 := congrArg C.ι h
  rw [iota_aB, iota_aB] at h1
  exact (ainf_isDomain_and_injective l).2.2 (GlobalTheory.T.algebraMap_ainfInvPrime_bdRPlus_injective l (dR_inj h1))
theorem fil0 (C : Core l) (a : Per.Ainf l) : C.ι (Per.aB l a) ∈ Per.FilD l 0 := by
  rw [iota_aB]
  exact ((GlobalTheory.T.bdR_filtration_laws l).2.2.2.2.2.2 0 _).2 (ev_zero _)
theorem fil1 (C : Core l) (a : Per.Ainf l) :
    C.ι (Per.aB l a) ∈ Per.FilD l 1 ↔ ∃ b : Per.Ainf l, a = xi C.ε * b := by
  rw [iota_aB]
  refine ((GlobalTheory.T.bdR_filtration_laws l).2.2.2.2.2.2 1 _).trans ?_
  rw [← (thetaD_props l).2.1, (thetaD_props l).2.2.2.1]
  refine Iff.trans ?_ (theta_eq_zero_iff_xi_dvd l C.ε (core_isEps l C) a)
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
theorem teich (C : Core l) (c : ↥(MaximalUnramifiedExtension l)) (m : ℕ) (hm : 0 < m) (hl : ¬ l ∣ m) (hc : (c : Om l) ^ m = 1)
    (xb : Per.Fl l) (h : IsTiltOf (c : Om l) m xb) : Per.aB l (Per.tm xb) = C.u c := by
  apply (GlobalTheory.T.localPeriodRingsData_unramified_laws l C).2.2.2.1
  rw [iota_aB, C.ι_u, ((GlobalTheory.T.rootOfUnity_prime_to_teichmuller_lift l C.o C.o_sec c m hm hl hc).2 xb h).2.2]
theorem sigD_o (C : Core l) (g : GQ l) (x : Om l) :
    Per.σD g (algebraMap (Per.BdRp l) (Per.BdR l) (C.o x)) =
      algebraMap (Per.BdRp l) (Per.BdR l) (C.o (g x)) := by
  rw [(ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.1, (GlobalTheory.T.bdRPlus_simple_roots_section_unique_equivariant l C.o C.o_sec).2.2]
theorem chi_cyc (C : Core l) (g : GQ l) (m : ℕ) (x : Om l) (hx : x ^ (l ^ m) = 1) :
    ∃ a : ℕ, ‖((C.χ g : ℤ_[l]) : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g x = x ^ a := by
  refine ⟨_, ?_, C.χ_cyc g m x hx⟩
  have h : ((C.χ g : ℤ_[l]) - ((PadicInt.toZModPow m (C.χ g : ℤ_[l])).val : ℤ_[l])) ∈
      Ideal.span {(l : ℤ_[l]) ^ m} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 h
  rw [PadicInt.norm_def] at h2
  exact_mod_cast h2
theorem algB (C : Core l) (c : ℚ_[l]) :
    eB C (algebraMap ℚ_[l] (ringsOf C).B c) = C.u (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) c) := rfl
theorem algU (C : Core l) (c : ↥(MaximalUnramifiedExtension l)) : eB C (algebraMap ↥(MaximalUnramifiedExtension l) (ringsOf C).B c) = C.u c := rfl
theorem algD (C : Core l) (c : ℚ_[l]) : eD C (algebraMap ℚ_[l] (ringsOf C).BdR c) =
    algebraMap (Per.BdRp l) (Per.BdR l) (C.o (algebraMap ℚ_[l] (Om l) c)) := rfl
theorem algO (C : Core l) (x : Om l) : eD C (algebraMap (Om l) (ringsOf C).BdR x) =
    algebraMap (Per.BdRp l) (Per.BdR l) (C.o x) := rfl
def conj {A A' B B' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] (e : A ≃+* A') (e' : B ≃+* B')
    (f : A' →+* B') : A →+* B := (e'.symm.toRingHom.comp f).comp e.toRingHom
theorem conj_apply {A A' B B' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] (e : A ≃+* A')
    (e' : B ≃+* B') (f : A' →+* B') (x : A) : e' (conj e e' f x) = f (e x) := e'.apply_symm_apply _
def actQ (C : Core l) : GQ l →* ((ringsOf C).B ≃ₐ[ℚ_[l]] (ringsOf C).B) :=
  actAlg (fun g => conj (eB C) (eB C) (Per.σB g))
    (fun g h x => (eB C).injective (by simp only [conj_apply]; exact (ActLaws.act_laws l).1 g h _))
    (fun x => (eB C).injective (by simp only [conj_apply]; exact (ActLaws.act_laws l).2.1 _))
    (fun g c => (eB C).injective (by
      rw [conj_apply, algB]
      exact (GlobalTheory.T.localPeriodRingsData_unramified_laws l C).2.1 g _ _ (g.commutes c)))
theorem actQ_apply (C : Core l) (g : GQ l) (b : (ringsOf C).B) : eB C (actQ C g b) = Per.σB g (eB C b) :=
  conj_apply _ _ _ _
def actQdR (C : Core l) : GQ l →* ((ringsOf C).BdR ≃ₐ[ℚ_[l]] (ringsOf C).BdR) :=
  actAlg (fun g => conj (eD C) (eD C) (Per.σD g))
    (fun g h x => (eD C).injective (by simp only [conj_apply]; exact (ActLaws.act_laws l).2.2.1 g h _))
    (fun x => (eD C).injective (by simp only [conj_apply]; exact (ActLaws.act_laws l).2.2.2.1 _))
    (fun g c => (eD C).injective (by rw [conj_apply, algD, sigD_o, g.commutes]))
theorem actQdR_apply (C : Core l) (g : GQ l) (b : (ringsOf C).BdR) :
    eD C (actQdR C g b) = Per.σD g (eD C b) :=
  conj_apply _ _ _ _
def phiB (C : Core l) : (ringsOf C).B →ₐ[ℚ_[l]] (ringsOf C).B :=
  { conj (eB C) (eB C) (Per.φB l) with
    commutes' := fun c => (eB C).injective (by
      refine (conj_apply _ _ _ _).trans ?_
      rw [algB, (GlobalTheory.T.localPeriodRingsData_unramified_laws l C).1, C.σ.commutes]) }
theorem phiB_apply (C : Core l) (b : (ringsOf C).B) : eB C (phiB C b) = Per.φB l (eB C b) :=
  conj_apply _ _ _ _
def iotaB (C : Core l) : (ringsOf C).B →ₐ[ℚ_[l]] (ringsOf C).BdR :=
  { conj (eB C) (eD C) C.ι with
    commutes' := fun c => (eD C).injective (by
      refine (conj_apply _ _ _ _).trans ?_
      rw [algB, algD, C.ι_u]
      rfl) }
theorem iotaB_apply (C : Core l) (b : (ringsOf C).B) : eD C (iotaB C b) = C.ι (eB C b) :=
  conj_apply _ _ _ _
def iA (C : Core l) : Per.Ainf l →+* (ringsOf C).B := (eB C).symm.toRingHom.comp (Per.aB l)
theorem iA_apply (C : Core l) (a : Per.Ainf l) : eB C (iA C a) = Per.aB l a := (eB C).apply_symm_apply _
theorem iA_inj (C : Core l) : Function.Injective (iA C) := fun a b h =>
  aB_inj C (by rw [← iA_apply C, h, iA_apply])
theorem iA_act (C : Core l) (g : GQ l) (a : Per.Ainf l) : iA C (Per.σA g a) = actQ C g (iA C a) :=
  (eB C).injective (by rw [actQ_apply, iA_apply, iA_apply, (ActLaws.act_laws l).2.2.2.2.2.1])
theorem iA_phi (C : Core l) (a : Per.Ainf l) : iA C (WittVector.frobenius a) = phiB C (iA C a) :=
  (eB C).injective (by rw [phiB_apply, iA_apply, iA_apply, (ActLaws.act_laws l).2.2.2.2.2.2.1, GlobalTheory.RingBasics.φA_apply])
theorem iota_iA (C : Core l) (a : Per.Ainf l) : eD C (iotaB C (iA C a)) = C.ι (Per.aB l a) := by
  rw [iotaB_apply, iA_apply]
attribute [local irreducible] actQ actQdR phiB iotaB iA
def pd (C : Core l) (K : FinExt l) :
    WeaklyAdmissibleFiltrations.PeriodData ↥(GK K) ℚ_[l] ↥(K0 K) ↥K.1 (ringsOf C).B (ringsOf C).BdR :=
  (GlobalTheory.T.exists_concretePeriodDatum_padicFiniteExtension l C K).choose
theorem pd_real (C : Core l) (K : FinExt l) : IsRealPD C K (pd C K) := (GlobalTheory.T.exists_concretePeriodDatum_padicFiniteExtension l C K).choose_spec
def prime (C : Core l) : LocPrime l where
  R := ringsOf C
  PD := pd C
  actQ := actQ C
  actQdR := actQdR C
  φB := phiB C
  ιB := iotaB C
  tB := (eB C).symm (algebraMap (Per.Acris l) (Per.Bcris l) C.t)
  χQ := (Units.map (PadicInt.Coe.ringHom (p := l)).toMonoidHom).comp C.χ
  PD_p K := (pd_real C K).p
  PD_actB K g b := (eB C).injective (((pd_real C K).actB g b).trans (actQ_apply C _ b).symm)
  PD_actdR K g b := (eD C).injective (((pd_real C K).actdR g b).trans (actQdR_apply C _ b).symm)
  PD_φ K b := (eB C).injective (((pd_real C K).φ b).trans (phiB_apply C b).symm)
  PD_ι K b := (eD C).injective (((pd_real C K).ι b).trans (iotaB_apply C b).symm)
  period_datum_t_eq K := (eB C).injective ((pd_real C K).t.trans ((eB C).apply_symm_apply _).symm)
  PD_χ K g := (pd_real C K).χ g
  PD_Fil K K' a := Set.ext fun x => ((pd_real C K).fil a x).trans ((pd_real C K').fil a x).symm
  actQ_Kur g c c' h := (eB C).injective (by
    rw [actQ_apply, algU, algU]
    exact (GlobalTheory.T.localPeriodRingsData_unramified_laws l C).2.1 g c c' h)
  actQdR_Om g x := (eD C).injective (by rw [actQdR_apply, algO, algO, sigD_o])
  PD_σ K x hx := by
    rw [(pd_real C K).σ x ⟨x, x.2.2⟩ rfl]
    exact (frob_laws l C.σ C.σ_root).1 ⟨x, x.2.2⟩ hx
  χQ_cyc g m ζ h := chi_cyc C g m ζ h
  ζQ := C.ζ
  ζQ_zero := C.ζ_zero
  ζQ_succ := C.ζ_succ
  ζQ_one := C.ζ_one
  v LL := (exists_addValuation_normalised l LL).choose
  v_l LL := (exists_addValuation_normalised l LL).choose_spec.1
  v_O LL := (exists_addValuation_normalised l LL).choose_spec.2
def ainf (C : Core l) : LocAinf l (prime C) where
  actC := actRing Per.σC GlobalTheory.RingBasics.σC_mul GlobalTheory.RingBasics.σC_one
  actC_ext g x := GlobalTheory.RingBasics.σC_coe g x
  actC_norm g y := GlobalTheory.RingBasics.norm_σC g y
  actT := actRing (B := OCb l) Per.σF GlobalTheory.RingBasics.σF_mul GlobalTheory.RingBasics.σF_one
  actT_coeff g x n y h := coeff_galois_tilt l g x n y h
  ζ := rootT C.ε
  ζ_zero := Subtype.ext (by rw [C.ε_root, C.ζ_zero, map_one]; rfl)
  ζ_succ n := Subtype.ext (by
    have h := C.ε_root n
    rw [← C.ζ_succ, map_pow, ← C.ε_root] at h
    exact h.symm)
  ζ_one h := C.ζ_one ((algebraMap (Om l) ℂ_[l]).injective (by rw [← C.ε_root, h, map_one]; rfl))
  ε := C.ε
  ε_coeff n := eps_coeff l C n
  ιA := iA C
  ιA_inj := iA_inj C
  ιA_act g a := by
    have h : WittVector.map (actRing (B := OCb l) Per.σF GlobalTheory.RingBasics.σF_mul GlobalTheory.RingBasics.σF_one g).toRingHom a = Per.σA g a :=
      WittVector.ext fun n => (WittVector.map_coeff _ _ _).trans (GlobalTheory.RingIface.sigA_coeff l g a n).symm
    exact (congrArg (iA C) h).trans (iA_act C g a)
  ιA_φ a := iA_phi C a
  ζ_eq m := C.ε_root m
  ainf_image_mem_filtration_zero K a := ((pd_real C K).fil 0 _).2 ((iota_iA C a).symm ▸ fil0 C a)
  ainf_image_mem_filtration_one_iff K a := ((pd_real C K).fil 1 _).trans (by
    refine Iff.trans ?_ (fil1 C a)
    rw [← iota_iA]
    exact Iff.rfl)
  ιA_teich c m hm hl hc xb h := (eB C).injective
    ((iA_apply C _).trans ((teich C c m hm hl hc xb h).trans (algU C c).symm))
def tied (C : Core l) : LocTied l (prime C) (ainf C) where
  eB := eB C
  eD := eD C
  zB z := (algB C _).trans ((GlobalTheory.T.localPeriodRingsData_unramified_laws l C).2.2.1 z)
  zD z := (algD C _).trans ((congrArg _ (C.o_sec.z z)).trans (GlobalTheory.RingIface.zD_eq_alg l z).symm)
  om x := ⟨C.o x, algO C x, C.o_sec.th x⟩
  actB := actQ_apply C
  actD := actQdR_apply C
  frob := phiB_apply C
  incl := by
    have h : ((eD C).toRingHom.comp (iotaB C : (ringsOf C).B →+* (ringsOf C).BdR)).comp
        (eB C).symm.toRingHom = C.ι :=
      RingHom.ext fun b => (iotaB_apply C _).trans (congrArg C.ι ((eB C).apply_symm_apply b))
    exact h.symm ▸ (GlobalTheory.T.localPeriodRingsData_unramified_laws l C).2.2.2.2.2
  fil K a x := (pd_real C K).fil a x
  t := ⟨C.j C.t, (GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR l C.ε C.t (core_isEps l C).1 C.t_log).2.2.2 C.j C.j_cris,
    (iotaB_apply C _).trans ((congrArg C.ι ((eB C).apply_symm_apply _)).trans (C.ι_j C.t))⟩
  ιA a := iA_apply C a
end GlobalTheory.MemLoc.PrimeEx
namespace GlobalTheory.MemLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
end GlobalTheory.MemLoc


