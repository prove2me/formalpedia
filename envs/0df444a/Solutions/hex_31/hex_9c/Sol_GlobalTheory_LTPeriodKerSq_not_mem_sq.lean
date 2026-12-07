-- Prove2me | solution 1 for GlobalTheory.LTPeriodKerSq.not_mem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:42:16.00132+00:00
-- url     : https://prove2.me/submissions/77412277-dbaa-4c9a-9220-af425b0cfa00

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernel
import Theorems.hex_ef.hex_92.Thm_GlobalTheory_LTPeriodKerSq_intToOC_mem_max
import Theorems.hex_0a.hex_5a.Thm_GlobalTheory_LTPeriodKerSq_not_sq_dvd
import Theorems.hex_28.hex_1d.Thm_GlobalTheory_LTPeriodKerSq_eq_zero_of_red
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_AinfK_frobq_bijective
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_AinfK_ker_thetaK
import Theorems.hex_0d.hex_cb.Thm_GlobalTheory_AinfK_red_frobq
import Theorems.hex_de.hex_5e.Thm_GlobalTheory_AinfK_red_teich
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_67.hex_47.Thm_GlobalTheory_MemLoc_FundOnto_untilt_surjective
import Theorems.hex_45.hex_ec.Thm_GlobalTheory_Per_AinfComplete_nilpotent_of_not_isUnit
import Theorems.hex_d7.hex_d3.Thm_GlobalTheory_Per_AinfComplete_perfection_haus
import Theorems.hex_d1.hex_fb.Thm_GlobalTheory_Per_AinfComplete_perfection_isUnit
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.Prism IsLocalRing
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LTPeriodKerSq
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
open GlobalTheory.Per.AinfComplete
namespace GlobalTheory.LTPeriodKerSq
theorem _root_.solution {π : ↥(OL K)} (hπ : Irreducible π) {ω : AK K} (hω0 : ω ≠ 0) (hθ : thetaK K ω = 0)
    (hF : frobq K ω = inO K π * ω + ω ^ resCard K) : ω ∉ RingHom.ker (thetaK K) ^ 2 := by
  intro hω2
  obtain ⟨p, hp⟩ := GlobalTheory.MemLoc.FundOnto.untilt_surjective l (intToOC K π)
  have hker := ker_thetaK hπ hp
  have hq : 2 ≤ resCard K :=
    hl.out.two_le.trans (Nat.le_self_pow (card_res' K).1 l)
  obtain ⟨r, hr⟩ : ∃ r, resCard K = r + 2 := ⟨resCard K - 2, by omega⟩
  have hr' : l ^ fK K = r + 2 := hr
  rw [hr] at hF
  have hdiv : ∀ x, thetaK K x = 0 ↔ eta π p ∣ x := fun x => by
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton]
  have hη0 : eta π p ≠ 0 := fun h => hω0 (zero_dvd_iff.1 (h ▸ (hdiv ω).1 hθ))
  have hηp : Prime (eta π p) := by
    rw [← Ideal.span_singleton_prime hη0, ← hker]
    exact RingHom.ker_isPrime _
  have hϖ0 : intToOC K π ≠ 0 := (map_ne_zero_iff _ (GlobalTheory.BKReal.intToOC_injective K)).2 hπ.ne_zero
  rw [hker, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hω2
  obtain ⟨G, hG⟩ := (frobq_bijective K).2.hasRightInverse
  let w : ℕ → AK K := fun n => G^[n] ω
  have hw : ∀ n, frobq K (w (n + 1)) = w n := fun n => by
    simp only [w, Function.iterate_succ_apply']
    exact hG _
  have hFw : ∀ n, frobq K (w n) = inO K π * w n + w n ^ (r + 2) := fun n => by
    induction n with
    | zero => exact hF
    | succ n ih =>
      refine (frobq_bijective K).1 ?_
      rw [map_add, map_mul, map_pow, frobq_inO, hw, ih]
  have hrec : ∀ n, w n = inO K π * w (n + 1) + w (n + 1) ^ (r + 2) := fun n => by rw [← hFw, hw]
  have hall : ∀ n, eta π p ^ 2 ∣ w n := fun n => by
    induction n with
    | zero => exact hω2
    | succ n ih =>
      rw [hrec n] at ih
      by_cases hu : eta π p ∣ w (n + 1)
      · obtain ⟨a, ha⟩ := hu
        rw [ha, show inO K π * (eta π p * a) + (eta π p * a) ^ (r + 2) =
          eta π p * (inO K π * a + eta π p * (eta π p ^ r * a ^ (r + 2))) by ring, sq,
          mul_dvd_mul_iff_left hη0, dvd_add_left (dvd_mul_right _ _)] at ih
        rcases hηp.dvd_or_dvd ih with h | h
        · exact absurd (thetaK_inO π ▸ (hdiv _).2 h) hϖ0
        · rw [ha, sq]
          exact mul_dvd_mul_left _ h
      · rw [show inO K π * w (n + 1) + w (n + 1) ^ (r + 2) =
          w (n + 1) * (inO K π + w (n + 1) ^ (r + 1)) by ring] at ih
        exact (not_sq_dvd hπ hp r (hrec (n + 1)) (hηp.pow_dvd_of_dvd_mul_left 2 hu ih)).elim
  have hre : red K (eta π p) = p := by
    rw [eta, map_sub, red_teich, red_inO_eq_zero hπ.not_isUnit, sub_zero]
  have hred : ∀ n, red K ω = red K (w n) ^ (r + 2) ^ n := fun n => by
    induction n with
    | zero => simp [w]
    | succ n ih => rw [ih, ← hw n, red_frobq, hr', ← pow_mul, ← pow_succ']
  have hpu : ¬ IsUnit p := fun h => intToOC_mem_max hπ (hp ▸ h.map PreTilt.untilt)
  have h1 : IsNilpotent (Perfection.coeff (ModP (OC l) l) l 0 p) :=
    nilpotent_of_not_isUnit l _ fun h => hpu (perfection_isUnit _ h)
  refine hω0 (eq_zero_of_red hπ r hF (perfection_haus (p := l) (R := ModP (OC l) l) h1 (red K ω) fun n => ?_))
  have h2 : p ∣ red K (w n) := by
    rw [← hre]
    exact map_dvd _ ((dvd_pow_self _ two_ne_zero).trans (hall n))
  have h3 : p ^ n ∣ red K ω := by
    rw [hred n]
    exact (pow_dvd_pow p (Nat.lt_pow_self (by omega)).le).trans (pow_dvd_pow_of_dvd h2 _)
  exact h3
end GlobalTheory.LTPeriodKerSq
