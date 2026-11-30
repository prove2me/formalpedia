-- Prove2me | solution 1 for CrisAway.Bridge.CrisLoc.CrisAwayLemmas.away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:37:32.595566+00:00
-- url     : https://prove2.me/submissions/a7b2f8fd-4467-469a-8a86-1ceb09284635

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Theorems.hex_52.hex_7e.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_p_dvd_pow
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_26.hex_82.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_assoc_log
import Theorems.hex_e5.hex_13.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_isUnit_log_iff
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_14.hex_a1.Thm_Reformulated_AutPerF_Bcris_isUnit_logTeich
import Theorems.hex_cb.hex_a0.Thm_Reformulated_AutPerF_Bcris_isUnit_p
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_63.hex_4e.Thm_Reformulated_AutPerF_isPrimitive_eps
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open CrisAway
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisAway.Bridge CrisAway.Bridge.CrisLoc CrisAway.Bridge.CrisLoc.CrisAwayLemmas
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [IsDomain R] [CharZero R]
namespace CrisAway.Bridge.CrisLoc.CrisAwayLemmas
theorem _root_.solution [ValuationRing R] [IsAlgClosed (FractionRing R)] (η : tateModule p R) (hη : η ≠ 1) :
    IsLocalization.Away (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1))
      (Bcris p R) := by
  have h1 := assoc_log η
  have h2 := p_dvd_pow _ (theta_mu η)
  generalize algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1) = μ at *
  have hμ : IsUnit (algebraMap (Acris p R) (Localization.Away μ) μ) :=
    IsLocalization.Away.algebraMap_isUnit μ
  have hp : IsUnit (p : Localization.Away μ) := by
    have := map_dvd (algebraMap (Acris p R) (Localization.Away μ)) h2
    rw [map_natCast, map_pow] at this
    exact isUnit_of_dvd_unit this (hμ.pow _)
  have hB : IsUnit (algebraMap (Acris p R) (Bcris p R) μ) :=
    isUnit_of_dvd_unit (map_dvd _ h1.dvd)
      ((isUnit_log_iff _ Bcris.isUnit_p (isPrimitive_eps p R) hη).2
        (Bcris.isUnit_logTeich (isPrimitive_eps p R)))
  let f : Bcris p R →+* Localization.Away μ :=
    Bcris.lift (BcrisPlus.lift (algebraMap _ _) hp) fun ε hε => by
      rw [BcrisPlus.lift_algebraMap]
      exact (isUnit_log_iff _ hp hε hη).1 (isUnit_of_dvd_unit (map_dvd _ h1.symm.dvd) hμ)
  have hf : ∀ x : Acris p R, f (algebraMap _ _ x) = algebraMap _ _ x := fun x => by
    rw [IsScalarTower.algebraMap_apply (Acris p R) (BcrisPlus p R) (Bcris p R)]
    exact (Bcris.lift_algebraMap _ _ _).trans (BcrisPlus.lift_algebraMap _ _ _)
  let g : Localization.Away μ →+* Bcris p R := IsLocalization.Away.lift μ hB
  have hg : ∀ x : Acris p R, g (algebraMap _ _ x) = algebraMap _ _ x := fun x =>
    IsLocalization.Away.lift_eq _ _ x
  have hfg : f.comp g = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers μ) (RingHom.ext fun x => by
      simp only [RingHom.comp_apply, RingHom.id_apply, hg, hf])
  have hgf : g.comp f = RingHom.id _ := by
    refine Bcris.hom_ext fun y => ?_
    refine RingHom.congr_fun (BcrisPlus.hom_ext
      (f := (g.comp f).comp (algebraMap (BcrisPlus p R) (Bcris p R)))
      (g := algebraMap (BcrisPlus p R) (Bcris p R)) fun x => ?_) y
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, RingHom.comp_apply, hf, hg]
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers μ)
    (AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom g f hgf hfg) hg)
end CrisAway.Bridge.CrisLoc.CrisAwayLemmas
