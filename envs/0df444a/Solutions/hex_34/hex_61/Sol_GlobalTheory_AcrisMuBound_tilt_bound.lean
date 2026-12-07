-- Prove2me | solution 1 for GlobalTheory.AcrisMuBound.tilt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:22.815233+00:00
-- url     : https://prove2.me/submissions/27a18493-0fb5-46dc-9a5c-7ae3d0e85318

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationBoundOfPrimePowDvdMuPowAcris
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_1b.hex_51.Thm_GlobalTheory_CycTrace_norm_sub_one_pow_totient
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_a5.hex_ee.Thm_GlobalTheory_RingBasics_norm_p_lt
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_RingBasics_p_ne_zero
import Theorems.hex_e2.hex_17.Thm_GlobalTheory_TiltAbs_norm_le_one
import Theorems.hex_a4.hex_f1.Thm_GlobalTheory_TiltAbs_untilt_add
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one
import Theorems.hex_34.hex_b5.Thm_NormPrimeLtOne_Bridge_RingBasics_norm_p_lt
import Theorems.hex_d6.hex_e5.Thm_PrimeNeZero_Bridge_RingBasics_p_ne_zero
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AcrisMuBound
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.AcrisMuBound
theorem _root_.solution (hl2 : l ≠ 2) {ε ϖ : OCb l} (hε : IsEps ε) (hϖ : ϖ.untilt = (l : Per.OC l)) {N j : ℕ}
    (h : ϖ ^ N ∣ (ε - 1) ^ j) : (l - 1) * N ≤ l * j := by
  obtain ⟨hε1, δ, hδ, hδ1⟩ := hε
  have hl3 : 3 ≤ l := by have := hl.out.two_le; omega
  set ζ : ℂ_[l] := ((δ.untilt : Per.OC l) : ℂ_[l]) with hζ
  have hζl : ζ ^ l = 1 := by
    have h1 : δ.untilt ^ l = 1 := by rw [← map_pow, hδ, hε1]
    have := congrArg Subtype.val h1
    push_cast at this
    exact this
  have hζ1 : ζ ≠ 1 := fun h1 => hδ1 (Subtype.ext (by rw [OneMemClass.coe_one]; exact h1))
  have hprim : IsPrimitiveRoot ζ l := by
    have := IsPrimitiveRoot.orderOf ζ; rwa [orderOf_eq_prime hζl hζ1] at this
  have ha : ‖ζ - 1‖ ^ (l - 1) = ‖((l : ℕ) : ℂ_[l])‖ := by
    have := GlobalTheory.CycTrace.norm_sub_one_pow_totient (K := ℂ_[l]) l 0 ζ (by simpa using hprim)
    simpa [Nat.totient_prime hl.out] using this
  set a := ‖ζ - 1‖
  set b := ‖((l : ℕ) : ℂ_[l])‖
  have hb0 : 0 < b := norm_pos_iff.2 GlobalTheory.RingBasics.p_ne_zero
  have hb1 : b < 1 := GlobalTheory.RingBasics.norm_p_lt
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := by
    by_contra hc
    have : 1 ≤ a ^ (l - 1) := one_le_pow₀ (not_lt.1 hc)
    linarith
  have hba : b < a := by
    have h1 : a ^ (l - 2) < 1 := pow_lt_one₀ ha0 ha1 (by omega)
    have h2 : a ^ (l - 1) = a * a ^ (l - 2) := by
      rw [← pow_succ']; congr 1; omega
    have ha0' : 0 < a := by
      rcases ha0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_pow (by omega)] at ha; linarith
    nlinarith

  obtain ⟨t, ht⟩ := GlobalTheory.TiltAbs.untilt_add (δ - 1) 1
  rw [sub_add_cancel, map_one] at ht
  set d : ℂ_[l] := (((δ - 1).untilt : Per.OC l) : ℂ_[l])
  have hd : a ≤ ‖d‖ := by
    have h1 : ζ - 1 = d + (l : ℂ_[l]) * ((t : Per.OC l) : ℂ_[l]) := by
      have := congrArg Subtype.val ht
      push_cast at this
      rw [hζ, this]; ring
    have h2 : ‖(l : ℂ_[l]) * ((t : Per.OC l) : ℂ_[l])‖ < a := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (GlobalTheory.TiltAbs.norm_le_one t)) hba
    have h3 : a ≤ max ‖d‖ ‖(l : ℂ_[l]) * ((t : Per.OC l) : ℂ_[l])‖ := by
      have := IsUltrametricDist.norm_add_le_max d ((l : ℂ_[l]) * ((t : Per.OC l) : ℂ_[l]))
      rw [← h1] at this
      exact this
    rcases le_max_iff.1 h3 with h | h
    · exact h
    · exact absurd h (not_le.2 h2)

  have hεδ : ε - 1 = (δ - 1) ^ l := by rw [sub_pow_char, one_pow, hδ]
  obtain ⟨c, hc⟩ := map_dvd (PreTilt.untilt (O := Per.OC l) (p := l)) h
  rw [map_pow, map_pow, hϖ, hεδ, map_pow] at hc
  have hc' := congrArg (fun z : Per.OC l => ‖(z : ℂ_[l])‖) hc
  push_cast at hc'
  rw [norm_mul, norm_pow, norm_pow, norm_pow] at hc'
  have h4 : ‖d‖ ^ (l * j) ≤ b ^ N := by
    rw [pow_mul]
    rw [hc']
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (GlobalTheory.TiltAbs.norm_le_one c)
  have h5 : a ^ (l * j) ≤ b ^ N := (pow_le_pow_left₀ ha0 hd _).trans h4
  have h6 : b ^ (l * j) ≤ b ^ ((l - 1) * N) := by
    calc b ^ (l * j) = (a ^ (l - 1)) ^ (l * j) := by rw [ha]
      _ = (a ^ (l * j)) ^ (l - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (b ^ N) ^ (l - 1) := pow_le_pow_left₀ (pow_nonneg ha0 _) h5 _
      _ = b ^ ((l - 1) * N) := by rw [← pow_mul, mul_comm]
  exact (pow_le_pow_iff_right_of_lt_one₀ hb0 hb1).1 h6
end GlobalTheory.AcrisMuBound
