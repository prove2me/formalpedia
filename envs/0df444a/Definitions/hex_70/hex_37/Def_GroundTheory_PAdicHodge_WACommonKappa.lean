-- Prove2me | Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
-- name    : GroundTheory_PAdicHodge_WACommonKappa
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T23:58:25.233144+00:00
-- url     : https://prove2.me/theorems/70374b50-9690-532b-b2f8-27793da9d3e8
-- title:
--   WACommon Kappa
-- statement:
--   Definitions and structural lemmas for WACommon Kappa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_8c.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_eq_of_pow_eq_one_of_theta_eq
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_29.hex_5f.Thm_GroundTheory_PAdicHodge_ACris_iota_algebraMap
import Theorems.hex_5b.hex_da.Thm_GroundTheory_PAdicHodge_ACris_norm_eq_one_of_pow_eq_one
import Theorems.hex_9f.hex_2a.Thm_GroundTheory_PAdicHodge_ACris_pow_eq_pow_mod_of_pow_eq_one
import Theorems.hex_90.hex_00.Thm_GroundTheory_PAdicHodge_ACris_rootOfUnity_compatible
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_ad.hex_39.Thm_GroundTheory_PAdicHodge_EigenWitt_wittToAInf_padicIntToWittFpbar
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_1d.hex_a6.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_coeff_ofCompatible
import Theorems.hex_c1.hex_f0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_preTilt_ext
import Theorems.hex_89.hex_cb.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_ofCompatible
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_74.hex_6e.Thm_GroundTheory_PAdicHodge_WittTilt_padicToWFrac_padicInt
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_0f.hex_36.Thm_GroundTheory_PAdicHodge_norm_eq_one_of_pow_eq_one
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace WittTilt
open _root_.WittVector PhiGamma EigenWitt ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
section Embeddings
theorem isUnit_of_isUnit_p {S : Type*} [CommRing S] (f : W̄ →+* S) (hf : IsUnit (f p))
    (y : nonZeroDivisors W̄) : IsUnit (f y) := by
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' (y : W̄) (nonZeroDivisors.coe_ne_zero y)
  rw [hu, map_mul, map_pow]
  exact (hf.pow _).mul (u.isUnit.map _)
theorem isUnit_wittFpbar_to_BCrisPlus (y : nonZeroDivisors W̄) :
    IsUnit (((algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)).comp
      ((algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p)).comp wittToAInf)) (y : W̄)) :=
  isUnit_of_isUnit_p _ (by rw [map_natCast]; exact isUnit_p_bCrisPlus) y
variable (p) in

def wittFpbarToBCrisPlus : WFrac p →+* BCrisPlus ℂ_[p] p :=
  IsLocalization.lift (M := nonZeroDivisors W̄) (isUnit_wittFpbar_to_BCrisPlus (p := p))
theorem wittFpbarToBCrisPlus_algebraMap (w : W̄) :
    wittFpbarToBCrisPlus p (algebraMap W̄ (WFrac p) w) =
      algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)
        (algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p) (wittToAInf w)) :=
  IsLocalization.lift_eq _ w
theorem iotaPlus_wittFpbarToBCrisPlus_algebraMap (w : W̄) :
    iotaPlus ℂ_[p] p (wittFpbarToBCrisPlus p (algebraMap W̄ (WFrac p) w)) =
      wittToBDeRhamPlus (normInteger ℂ_[p]) p (wittToAInf w) := by
  rw [wittFpbarToBCrisPlus_algebraMap, iotaPlus_algebraMap, iota_algebraMap]
theorem wittFpbarToBCrisPlus_injective : Function.Injective (wittFpbarToBCrisPlus p) := by
  have := (iotaPlus ℂ_[p] p).domain_nontrivial
  exact (wittFpbarToBCrisPlus p).injective
set_option maxHeartbeats 1600000 in
theorem wittFpbarToBCrisPlus_padicToWFrac (q : ℚ_[p]) :
    wittFpbarToBCrisPlus p (padicToWFrac p q) = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q := by
  have : (wittFpbarToBCrisPlus p).comp (padicToWFrac p) = padicToBCrisPlus :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun z => by
      show wittFpbarToBCrisPlus p (padicToWFrac p (algebraMap ℤ_[p] ℚ_[p] z)) =
        padicToBCrisPlus (algebraMap ℤ_[p] ℚ_[p] z)
      rw [padicToWFrac_padicInt, wittFpbarToBCrisPlus_algebraMap, wittToAInf_padicIntToWittFpbar,
        padicToBCrisPlus, IsLocalization.lift_eq]
      rfl)
  exact RingHom.congr_fun this q
theorem isUnit_wittFpbar_to_away_p (y : nonZeroDivisors W̄) :
    IsUnit ((algebraMap (AInf ℂ_[p] p) 𝔸).comp wittToAInf (y : W̄)) :=
  isUnit_of_isUnit_p _ (by
    rw [RingHom.comp_apply, map_natCast]
    simpa using IsLocalization.Away.algebraMap_isUnit (S := 𝔸) (p : AInf ℂ_[p] p)) y
variable (p) in

def wittFpbarToAway : WFrac p →+* 𝔸 :=
  IsLocalization.lift (M := nonZeroDivisors W̄) (isUnit_wittFpbar_to_away_p (p := p))
end Embeddings
section Unramified
theorem exists_fpbar_rootOfUnity {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m) (hc : m.Coprime p)
    (hζ : ζ ^ m = 1) :
    ∃ a : Fpbar p, a ^ m = 1 ∧ ((fontaineTheta (normInteger ℂ_[p]) p
      (teichmuller p (fpbarToPreTilt a)) : normInteger ℂ_[p]) : ℂ_[p]) = (ζ : ℂ_[p]) := by
  set z : ℕ → PadicAlgCl p := fun n => ζ ^ p ^ (n * (m.totient - 1))
  have hzm' : ∀ n, z n ^ m = 1 := fun n => by
    simp only [z]
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hzm : ∀ n, (z n : ℂ_[p]) ^ m = 1 := fun n => by
    rw [PadicComplex.coe_eq, ← map_pow, hzm' n, map_one]
  have hmem : ∀ n, (z n : ℂ_[p]) ∈ normInteger ℂ_[p] := fun n =>
    mem_normInteger.2 (ACris.norm_eq_one_of_pow_eq_one hm (hzm n)).le
  set y : ℕ → normInteger ℂ_[p] := fun n => ⟨(z n : ℂ_[p]), hmem n⟩
  have hy : ∀ n, y (n + 1) ^ p = y n := fun n => Subtype.ext (by
    simp only [y, SubmonoidClass.coe_pow]
    rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow]
    exact congrArg _ (rootOfUnity_compatible hm hc hζ n))
  set ζf : 𝒪♭ := IsPerfectoidField.ofCompatible p y hy
  have hζf : ζf ^ m = 1 := IsPerfectoidField.preTilt_ext p fun n => by
    rw [map_pow, IsPerfectoidField.coeff_ofCompatible, ← map_pow, map_one]
    have : y n ^ m = 1 := Subtype.ext (by
      simp only [y, SubmonoidClass.coe_pow, OneMemClass.coe_one]; exact hzm n)
    rw [this, map_one]
  have hfix : ζf ^ p ^ m.totient = ζf := by
    have hmod : p ^ m.totient % m = 1 % m := Nat.ModEq.pow_totient (Nat.Coprime.symm hc)
    rw [pow_eq_pow_mod_of_pow_eq_one hζf, hmod, ← pow_eq_pow_mod_of_pow_eq_one hζf, pow_one]
  obtain ⟨a, ha⟩ := exists_fpbarToPreTilt_eq (Nat.totient_pos.2 hm) hfix
  refine ⟨a, fpbarToPreTilt_injective (by rw [map_pow, ha, hζf, map_one]), ?_⟩
  rw [ha, fontaineTheta_teichmuller, IsPerfectoidField.untilt_ofCompatible]
  simp [y, z]
theorem iota_teichmuller_fpbar {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m) {a : Fpbar p}
    (ha : a ^ m = 1) (hθ : ((fontaineTheta (normInteger ℂ_[p]) p
      (teichmuller p (fpbarToPreTilt a)) : normInteger ℂ_[p]) : ℂ_[p]) = (ζ : ℂ_[p]))
    (hζ : ζ ^ m = 1) :
    iota ℂ_[p] p (algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p) (teichmuller p (fpbarToPreTilt a))) =
      algClToBdR p ζ := by
  have hT : (teichmuller p (fpbarToPreTilt a) : AInf ℂ_[p] p) ^ m = 1 := by
    rw [← map_pow, ← map_pow, ha, map_one, map_one]
  have hζ0 : (ζ : ℂ_[p]) ≠ 0 := by
    intro h
    have := ACris.norm_eq_one_of_pow_eq_one hm (show (ζ : ℂ_[p]) ^ m = 1 by
      rw [PadicComplex.coe_eq, ← map_pow, hζ, map_one])
    rw [h, norm_zero] at this
    exact zero_ne_one this
  apply eq_of_pow_eq_one_of_theta_eq hm
  · rw [← map_pow, ← map_pow, hT, map_one, map_one]
  · rw [← map_pow, hζ, map_one]
  · rw [thetaAlgHom_apply, thetaField_iota, theta_algebraMap, hθ, thetaAlgHom_algClToBdR]
  · rw [thetaAlgHom_algClToBdR]; exact hζ0
variable (p) in

def wittFpbarRangeBdR : Subalgebra ℚ_[p] 𝔹 :=
  { ((iotaPlus ℂ_[p] p).comp (wittFpbarToBCrisPlus p)).range with
    algebraMap_mem' := fun q => ⟨padicToWFrac p q, by
      rw [RingHom.comp_apply, wittFpbarToBCrisPlus_padicToWFrac, iotaPlus_algebraMap_padic]⟩ }
theorem unramifiedClosure_le_wittFpbarRange :
    (unramifiedClosure p).toSubalgebra ≤ (wittFpbarRangeBdR p).comap (algClToBdR p) := by
  rw [unramifiedClosure, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x]
  refine Algebra.adjoin_le fun ζ hζ => ?_
  obtain ⟨m, hm, hc, hζm⟩ := hζ
  obtain ⟨a, ha, hθ⟩ := exists_fpbar_rootOfUnity hm hc hζm
  refine ⟨algebraMap W̄ (WFrac p) (teichmuller p a), ?_⟩
  show iotaPlus ℂ_[p] p (wittFpbarToBCrisPlus p (algebraMap W̄ (WFrac p) (teichmuller p a))) =
    algClToBdR p ζ
  rw [iotaPlus_wittFpbarToBCrisPlus_algebraMap, wittToAInf, WittVector.map_teichmuller,
    ← iota_teichmuller_fpbar hm ha hθ hζm, iota_algebraMap]
theorem unramifiedToBCrisPlus_mem_range (u : unramifiedClosure p) :
    unramifiedToBCrisPlus u ∈ (wittFpbarToBCrisPlus p).range := by
  obtain ⟨w, hw⟩ := unramifiedClosure_le_wittFpbarRange u.2
  refine ⟨w, iotaPlus_injective (K := ℂ_[p]) (p := p) ?_⟩
  rw [iotaPlus_unramifiedToBCrisPlus]
  exact hw
variable (p) in

def wittFpbarRangeEquiv : WFrac p ≃+* (wittFpbarToBCrisPlus p).range :=
  RingEquiv.ofBijective (wittFpbarToBCrisPlus p).rangeRestrict
    ⟨fun _ _ h => wittFpbarToBCrisPlus_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
variable (p) in

def unramifiedToWFrac : unramifiedClosure p →+* WFrac p :=
  (wittFpbarRangeEquiv p).symm.toRingHom.comp
    ((unramifiedToBCrisPlus (p := p)).toRingHom.codRestrict _ unramifiedToBCrisPlus_mem_range)
end Unramified
end WittTilt
end GroundTheory.PAdicHodge


