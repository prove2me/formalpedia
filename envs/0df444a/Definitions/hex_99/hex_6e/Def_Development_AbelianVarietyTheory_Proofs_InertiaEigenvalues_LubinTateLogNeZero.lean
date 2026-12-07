-- Prove2me | Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:22:34.25499+00:00
-- url     : https://prove2.me/theorems/996ea323-f8a6-51db-b2e9-65a75d9f2d7d
-- title:
--   Lubin Tate Log Ne Zero
-- statement:
--   Definitions and structural lemmas for Lubin Tate Log Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateLogNeZero.lean

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_f9.hex_e5.Thm_CrisCompletionExists_Bridge_AdicMaps_exists_acris_completion
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_61.hex_c7.Thm_CrisZeroLeAlt_Bridge_acris0_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_28.hex_6a.Thm_GlobalTheory_AdicMaps_exists_acris_completion
import Theorems.hex_de.hex_c7.Thm_GlobalTheory_AdicMaps_padicMap_alg
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_AinfK_ker_thetaK
import Theorems.hex_ef.hex_a3.Thm_GlobalTheory_AinfK_thetaK_inA
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_c0.hex_74.Thm_GlobalTheory_BKReal_exists_gen
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_8d.hex_9e.Thm_GlobalTheory_DiscEval_eq_zero_of_dvd
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_54.hex_af.Thm_GlobalTheory_MemLoc_FundOnto_eq_zero_of_dvd
import Theorems.hex_29.hex_18.Thm_GlobalTheory_MemLoc_FundOnto_step
import Theorems.hex_67.hex_47.Thm_GlobalTheory_MemLoc_FundOnto_untilt_surjective
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_MemLoc_KerAll_step
import Theorems.hex_e0.hex_a8.Thm_GlobalTheory_MemLoc_PhiInj_acris0_le
import Theorems.hex_f7.hex_f9.Thm_GlobalTheory_MemLoc_XiHaus_eq_zero_of_dvd
import Theorems.hex_8d.hex_4f.Thm_GlobalTheory_MemLoc_XiSat_complete_quot
import Theorems.hex_6e.hex_0a.Thm_GlobalTheory_RingBasics_isUnit_nat
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_RingBasics_p_ne_zero
import Theorems.hex_54.hex_7b.Thm_GlobalTheory_RingIface_acris0_le
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_UnramIdem_exists_gen
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_b9.hex_36.Thm_NatIsUnit_Bridge_RingBasics_isUnit_nat
import Theorems.hex_8a.hex_b5.Thm_PadicMapAlgebra_Bridge_AdicMaps_padicMap_alg
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_d6.hex_e5.Thm_PrimeNeZero_Bridge_RingBasics_p_ne_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd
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
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open scoped Formalism.Per
namespace GlobalTheory.LogFirstOrder
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
abbrev Q : Type := AK K ⧸ RingHom.ker (thetaK K) ^ 2
abbrev QP : Type := Localization.Away ((l : ℕ) : Q K)
variable {K}
theorem l_ne_zero_OC : ((l : ℕ) : Per.OC l) ≠ 0 := by
  intro h
  apply GlobalTheory.RingBasics.p_ne_zero (p := l)
  rw [← map_natCast (algebraMap (Per.OC l) ℂ_[l]), h, map_zero]
theorem theta_eq_zero_of_pow_mul {n : ℕ} {c : AK K} (h : thetaK K ((l : AK K) ^ n * c) = 0) : thetaK K c = 0 := by
  rw [map_mul, map_pow, map_natCast] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ l_ne_zero_OC)
theorem eq_zero_OC {t : Per.OC l} (h : ∀ n : ℕ, ((l : ℕ) : Per.OC l) ^ n ∣ t) : t = 0 :=
  GlobalTheory.DiscEval.eq_zero_of_dvd (p := l) h
variable (K) in
theorem exists_gen : ∃ η : AK K, RingHom.ker (thetaK K) = Ideal.span {η} := by
  obtain ⟨π, hπ⟩ := exists_unif (K := K)
  obtain ⟨p, hp⟩ := GlobalTheory.MemLoc.FundOnto.untilt_surjective l (thetaK K (inO K π))
  exact ⟨_, ker_thetaK hπ (hp.trans (thetaK_inO π))⟩
theorem step {η : AK K} (hI : RingHom.ker (thetaK K) = Ideal.span {η}) (hη : η ≠ 0) {a c d : AK K} {n : ℕ}
    (h : η * a = (l : AK K) ^ n * c + η ^ 2 * d) : ∃ c', a = (l : AK K) ^ n * c' + η * d := by
  have hθη : thetaK K η = 0 := by
    have : η ∈ RingHom.ker (thetaK K) := by rw [hI]; exact Ideal.mem_span_singleton_self η
    exact this
  have h1 : thetaK K ((l : AK K) ^ n * c) = 0 := by
    have := congrArg (thetaK K) h
    rw [map_mul, hθη, zero_mul, map_add, map_mul (thetaK K) (η ^ 2), map_pow, hθη] at this
    simpa using this.symm
  have hc : c ∈ Ideal.span {η} := by rw [← hI]; exact theta_eq_zero_of_pow_mul h1
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 hc
  refine ⟨c', ?_⟩
  have h2 : η * (a - ((l : AK K) ^ n * c' + η * d)) = 0 := by
    rw [← hc'] at h
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hη)
theorem theta_eq_zero_of_sq {a : AK K} (h : a ∈ RingHom.ker (thetaK K) ^ 2) : thetaK K a = 0 :=
  RingHom.mem_ker.1 (Ideal.pow_le_self two_ne_zero h)
theorem mem_sq_of_forall {a : AK K}
    (h : ∀ n : ℕ, ∃ c : AK K, a - (l : AK K) ^ n * c ∈ RingHom.ker (thetaK K) ^ 2) :
    a ∈ RingHom.ker (thetaK K) ^ 2 := by
  obtain ⟨η, hI⟩ := exists_gen K
  have hmem : ∀ z : AK K, thetaK K z = 0 ↔ η ∣ z := fun z => by
    rw [← Ideal.mem_span_singleton, ← hI, RingHom.mem_ker]
  have hsq : ∀ z : AK K, z ∈ RingHom.ker (thetaK K) ^ 2 ↔ η ^ 2 ∣ z := fun z => by
    rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  by_cases hη : η = 0
  · have := GlobalTheory.AinfK.complete_l K
    have h0 : a = 0 := GlobalTheory.DiscEval.eq_zero_of_dvd (p := l) fun n => by
      obtain ⟨c, hc⟩ := h n
      rw [hsq, hη, zero_pow two_ne_zero, zero_dvd_iff, sub_eq_zero] at hc
      exact ⟨c, hc⟩
    rw [h0]
    exact zero_mem _
  have h1 : thetaK K a = 0 := eq_zero_OC fun n => by
    obtain ⟨c, hc⟩ := h n
    have := theta_eq_zero_of_sq hc
    rw [map_sub, map_mul, map_pow, map_natCast, sub_eq_zero] at this
    exact ⟨_, this⟩
  obtain ⟨b, rfl⟩ := (hmem a).1 h1
  have h2 : thetaK K b = 0 := eq_zero_OC fun n => by
    obtain ⟨c, hc⟩ := h n
    obtain ⟨d, hd⟩ := (hsq _).1 hc
    obtain ⟨c', hc'⟩ := step hI hη (a := b) (c := c) (d := d) (n := n) (by linear_combination hd)
    refine ⟨thetaK K c', ?_⟩
    rw [hc', map_add, map_mul, map_pow, map_natCast, (hmem _).2 (dvd_mul_right η d), add_zero]
  obtain ⟨e, rfl⟩ := (hmem b).1 h2
  exact (hsq _).2 ⟨e, by ring⟩
theorem mem_sq_of_l_mul {a : AK K} (h : (l : AK K) * a ∈ RingHom.ker (thetaK K) ^ 2) :
    a ∈ RingHom.ker (thetaK K) ^ 2 := by
  obtain ⟨η, hI⟩ := exists_gen K
  have hmem : ∀ z : AK K, thetaK K z = 0 ↔ η ∣ z := fun z => by
    rw [← Ideal.mem_span_singleton, ← hI, RingHom.mem_ker]
  have hsq : ∀ z : AK K, z ∈ RingHom.ker (thetaK K) ^ 2 ↔ η ^ 2 ∣ z := fun z => by
    rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h1 : thetaK K a = 0 :=
    theta_eq_zero_of_pow_mul (n := 1) (by rw [pow_one]; exact theta_eq_zero_of_sq h)
  obtain ⟨b, rfl⟩ := (hmem a).1 h1
  by_cases hη : η = 0
  · rw [hη, zero_mul]
    exact zero_mem _
  obtain ⟨d, hd⟩ := (hsq _).1 h
  have h3 : (l : AK K) * b = η * d := mul_left_cancel₀ hη (by linear_combination hd)
  have h2 : thetaK K b = 0 :=
    theta_eq_zero_of_pow_mul (n := 1) (by rw [pow_one, h3]; exact (hmem _).2 (dvd_mul_right η d))
  obtain ⟨e, rfl⟩ := (hmem b).1 h2
  exact (hsq _).2 ⟨e, by ring⟩
theorem eq_zero_of_l_mul_quot {q : Q K} (h : ((l : ℕ) : Q K) * q = 0) : q = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_natCast (Ideal.Quotient.mk (RingHom.ker (thetaK K) ^ 2)), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at h
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_sq_of_l_mul h)
theorem eq_zero_of_forall_dvd {q : Q K} (h : ∀ n : ℕ, ((l : ℕ) : Q K) ^ n ∣ q) : q = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_sq_of_forall fun n => ?_)
  obtain ⟨w, hw⟩ := h n
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨c, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_sub, map_mul, map_pow, map_natCast, hw, sub_self]
omit hl in

theorem precomplete_quot {A : Type} [CommRing A] (J : Ideal A) [IsPrecomplete (Ideal.span {(l : A)}) A] :
    IsPrecomplete (Ideal.span {((l : ℕ) : A ⧸ J)}) (A ⧸ J) where
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hf ⊢
    choose e he using fun n => hf (Nat.le_succ n)
    choose e' he' using fun n => Ideal.Quotient.mk_surjective (e n)
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (f 0)
    have hf' : ∀ n, f n = Ideal.Quotient.mk J (g - ∑ k ∈ Finset.range n, (l : A) ^ k * e' k) := fun n => by
      induction n with
      | zero => simp [hg]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← sub_sub, map_sub, ← ih, map_mul, map_pow, map_natCast, he', ← he]
        ring
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(l : A)})
      (fun n => g - ∑ k ∈ Finset.range n, (l : A) ^ k * e' k) fun {m n} hmn => by
        simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        rw [sub_sub_sub_cancel_left, ← Finset.sum_Ico_eq_sub _ hmn]
        exact Finset.dvd_sum fun k hk => (pow_dvd_pow _ (Finset.mem_Ico.1 hk).1).mul_right _
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hL
    refine ⟨Ideal.Quotient.mk J L, fun n => ?_⟩
    have := map_dvd (Ideal.Quotient.mk J) (hL n)
    rwa [map_pow, map_natCast, map_sub, ← hf'] at this
variable (K)
instance complete_quot : IsAdicComplete (Ideal.span {((l : ℕ) : Q K)}) (Q K) :=
  have := GlobalTheory.AinfK.complete_l K
  { precomplete_quot (l := l) (RingHom.ker (thetaK K) ^ 2) with
    haus' := fun q hq => eq_zero_of_forall_dvd fun n => by
      have := hq n
      rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this }
theorem isUnit_l_quot : IsUnit ((l : ℕ) : QP K) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := QP K) ((l : ℕ) : Q K)
  rwa [map_natCast] at h
theorem quot_injective : Function.Injective (algebraMap (Q K) (QP K)) :=
  IsLocalization.injective (M := Submonoid.powers ((l : ℕ) : Q K)) (QP K) (Submonoid.powers_le.2
    (mem_nonZeroDivisors_iff_left.2 fun _ h => eq_zero_of_l_mul_quot h))
def psiA : Per.Ainf l →+* Q K := (Ideal.Quotient.mk _).comp (inA K)
def lam : Per.AinfP l →+* QP K :=
  IsLocalization.Away.lift ((l : ℕ) : Per.Ainf l) (g := (algebraMap (Q K) (QP K)).comp (psiA K)) (by
    rw [map_natCast]; exact isUnit_l_quot K)
theorem lam_alg (a : Per.Ainf l) :
    lam K (algebraMap (Per.Ainf l) (Per.AinfP l) a) = algebraMap (Q K) (QP K) (psiA K a) :=
  IsLocalization.Away.lift_eq _ _ a
theorem lam_mem (y : Per.AinfP l) (hy : y ∈ Per.Acris0 l) : lam K y ∈ (algebraMap (Q K) (QP K)).range := by
  let S : Subalgebra (Per.Ainf l) (Per.AinfP l) :=
    { ((algebraMap (Q K) (QP K)).range.comap (lam K)).toSubsemiring with
      algebraMap_mem' := fun r => ⟨psiA K r, (lam_alg K r).symm⟩ }
  refine GlobalTheory.RingIface.acris0_le l S (fun x hx n y hn => ?_) hy
  · change lam K y ∈ (algebraMap (Q K) (QP K)).range
    have hxK : inA K x ∈ RingHom.ker (thetaK K) := by rw [RingHom.mem_ker, thetaK_inA]; exact hx
    have hnu : IsUnit ((n.factorial : ℕ) : QP K) := by
      have := (GlobalTheory.RingBasics.isUnit_nat l n.factorial (Nat.factorial_ne_zero n)).map (lam K)
      rwa [map_natCast] at this
    have e := congrArg (lam K) hn
    rw [map_mul, map_natCast, map_pow, lam_alg] at e
    rcases n with _ | _ | n
    · exact ⟨1, by simpa using e.symm⟩
    · exact ⟨psiA K x, by simpa using e.symm⟩
    · refine ⟨0, ?_⟩
      have h0 : psiA K x ^ (n + 1 + 1) = 0 := by
        rw [psiA, RingHom.comp_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hxK _)
      rw [← map_pow, h0, map_zero] at e
      rw [map_zero]
      exact (hnu.mul_right_eq_zero.1 e).symm
def equivRange : Q K ≃+* (algebraMap (Q K) (QP K)).range :=
  RingEquiv.ofBijective (algebraMap (Q K) (QP K)).rangeRestrict
    ⟨fun _ _ h => quot_injective K (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
def sig0 : Per.Acris0 l →+* Q K :=
  (equivRange K).symm.toRingHom.comp
    (((lam K).comp (Per.Acris0 l).val.toRingHom).codRestrict _ fun y => lam_mem K y.1 y.2)
theorem algebraMap_first_order_log (y : Per.Acris0 l) : algebraMap (Q K) (QP K) (sig0 K y) = lam K y :=
  congrArg Subtype.val ((equivRange K).apply_symm_apply ⟨lam K y, lam_mem K y.1 y.2⟩)
def sig : Per.Acris l →+* Q K :=
  (AdicCompletion.ofAlgEquiv (Ideal.span {((l : ℕ) : Q K)})).symm.toAlgHom.toRingHom.comp
    ((GlobalTheory.AdicMaps.padicMap l (sig0 K)).comp (GlobalTheory.AdicMaps.exists_acris_completion l).choose.toRingHom)
theorem sig_aC (a : Per.Ainf l) : sig K (aC l a) = psiA K a := by
  have h0 : (GlobalTheory.AdicMaps.exists_acris_completion l).choose (aC l a) =
      algebraMap (Per.Acris0 l) (AdicCompletion (Ideal.span {(l : Per.Acris0 l)}) (Per.Acris0 l)) (algebraMap (Per.Ainf l) (Per.Acris0 l) a) := by
    rw [← (GlobalTheory.AdicMaps.exists_acris_completion l).choose_spec, ← GlobalTheory.RingIface.tower]
  have h2 : sig0 K (algebraMap _ (Per.Acris0 l) a) = psiA K a :=
    quot_injective K ((algebraMap_first_order_log K _).trans (lam_alg K a))
  change (AdicCompletion.ofAlgEquiv (Ideal.span {((l : ℕ) : Q K)})).symm
    (GlobalTheory.AdicMaps.padicMap l (sig0 K) ((GlobalTheory.AdicMaps.exists_acris_completion l).choose (aC l a))) = _
  rw [h0, GlobalTheory.AdicMaps.padicMap_alg, h2]
  exact AdicCompletion.ofAlgEquiv_symm_of _ _
def rhoC : CK K →+* Q K :=
  GlobalTheory.AcrisK.lift (sig K) ((Ideal.Quotient.mk _).comp (inO K)) fun w => by
    rw [sig_aC, psiA, RingHom.comp_apply, RingHom.comp_apply]
    exact congrArg _ (inA_wA K w)
def rhoB : GlobalTheory.AcrisK.BK K →+* QP K := awayLift ((algebraMap (Q K) (QP K)).comp (rhoC K)) (isUnit_l_quot K)
end GlobalTheory.LogFirstOrder


