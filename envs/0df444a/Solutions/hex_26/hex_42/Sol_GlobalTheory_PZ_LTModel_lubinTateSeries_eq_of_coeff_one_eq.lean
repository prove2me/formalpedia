-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.lubinTateSeries_eq_of_coeff_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:32:12.21943+00:00
-- url     : https://prove2.me/submissions/c45015d2-b92d-4023-b773-c9184229f795

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {π : O} (hπ : Irreducible π) {q : ℕ} (hq : 2 ≤ q)
    {φ ψ : PowerSeries O} (h0 : PowerSeries.constantCoeff φ = 0) (h0' : PowerSeries.constantCoeff ψ = 0)
    (h1 : PowerSeries.coeff 1 φ = PowerSeries.coeff 1 ψ)
    (h : PowerSeries.C π * φ + φ ^ q =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries O) φ)
    (h' : PowerSeries.C π * ψ + ψ ^ q =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries O) ψ) : φ = ψ := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  set e : PowerSeries O := PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ (p + 2) with he
  have hs : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [he])
  let F : PowerSeries O →ₐ[O] PowerSeries O := PowerSeries.substAlgHom hs
  have hF : ∀ f : PowerSeries O, PowerSeries.subst e f = F f := fun f => by
    rw [← PowerSeries.coe_substAlgHom hs]
  have hX : F PowerSeries.X = PowerSeries.X * (PowerSeries.C π + PowerSeries.X ^ (p + 1)) := by
    rw [show F PowerSeries.X = e from PowerSeries.substAlgHom_X hs, he]; ring
  have hC : ∀ a : O, F (PowerSeries.C a) = PowerSeries.C a := fun a => F.commutes a
  rw [hF] at h h'
  have key : ∀ k : ℕ, PowerSeries.X ^ (k + 2) ∣ φ - ψ := by
    intro k
    induction k with
    | zero =>
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      interval_cases m
      · simp [h0, h0']
      · simp [h1]
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨S, hS, hS0⟩ : ∃ S : PowerSeries O, S * (φ - ψ) = φ ^ (p + 2) - ψ ^ (p + 2) ∧
          PowerSeries.constantCoeff S = 0 := by
        refine ⟨_, (Commute.all φ ψ).geom_sum₂_mul (p + 2), ?_⟩
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul, map_pow, map_pow, h0, h0', ← pow_add, zero_pow (by omega)]
      have e1 : PowerSeries.C π * (φ - ψ) + S * (φ - ψ) = F (φ - ψ) := by
        rw [hS, map_sub F]; linear_combination h - h'
      rw [hu, map_mul F, map_pow F, hX, mul_pow] at e1
      have e2 : PowerSeries.C π * u + S * u = (PowerSeries.C π + PowerSeries.X ^ (p + 1)) ^ (k + 2) * F u :=
        mul_left_cancel₀ (pow_ne_zero (k + 2) (PowerSeries.X_ne_zero (R := O))) (by linear_combination e1)
      have e3 : PowerSeries.constantCoeff (F u) = PowerSeries.constantCoeff u := by
        conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const u, map_add F, map_mul F, hX, hC]
        simp
      have e4 := congrArg PowerSeries.constantCoeff e2
      simp only [map_add, map_mul, map_pow, hS0, e3, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        zero_pow (Nat.succ_ne_zero p), add_zero, zero_mul] at e4
      have e5 : π * (1 - π ^ (k + 1)) * PowerSeries.constantCoeff u = 0 := by linear_combination e4
      have hne : (1 - π ^ (k + 1)) ≠ 0 := fun h1 =>
        hπ.not_isUnit (IsUnit.of_pow_eq_one (n := k + 1) (by linear_combination -h1) (Nat.succ_ne_zero k))
      have e6 : PowerSeries.constantCoeff u = 0 :=
        (mul_eq_zero.1 e5).resolve_left (mul_ne_zero hπ.ne_zero hne)
      obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.2 e6
      exact ⟨v, by rw [hu, hv]; ring⟩
  rw [← sub_eq_zero]
  ext n
  exact PowerSeries.X_pow_dvd_iff.1 (key n) n (by omega)
end GlobalTheory.PZ.LTModel
