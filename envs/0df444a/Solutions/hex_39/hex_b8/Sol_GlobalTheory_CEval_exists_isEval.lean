-- Prove2me | solution 1 for GlobalTheory.CEval.exists_isEval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:52.694018+00:00
-- url     : https://prove2.me/submissions/5a0e6485-583a-4371-a038-431ab4c818f5

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Theorems.hex_82.hex_ed.Thm_GlobalTheory_CEval_smodEq_of_dvd
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_CEval_dvd_of_smodEq
import Theorems.hex_3e.hex_76.Thm_GlobalTheory_CEval_eq_of_forall_dvd
import Theorems.hex_3e.hex_11.Thm_GlobalTheory_CEval_dvd_aeval_of_coeff
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CEval
variable {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory.CEval
theorem _root_.solution (p : ℕ) [IsAdicComplete (Ideal.span {(p : A)}) A] (x : σ → A)
    (hx : ∀ i, ∃ N : ℕ, (p : A) ∣ x i ^ N) :
    ∃ E : MvPowerSeries σ R →ₐ[R] A, IsEval p x E := by
  classical
  choose N hN using hx
  set S := ∑ i, N i
  have hS : ∀ i, (p : A) ∣ x i ^ S := fun i => (hN i).trans (pow_dvd_pow _
    (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)))
  let bx : ℕ → σ →₀ ℕ := fun K => Finsupp.equivFunOnFinite.symm fun _ => K
  have hbx : ∀ K (α : σ →₀ ℕ), α ≤ bx K ↔ ∀ i, α i ≤ K := fun K α => Finsupp.le_def
  let s : ℕ → MvPowerSeries σ R → A := fun m f => MvPolynomial.aeval x (trunc' R (bx (m * S)) f)
  have key := dvd_aeval_of_coeff (R := R) p x S hS
  have hcau : ∀ f m n, m ≤ n → (p : A) ^ m ∣ s m f - s n f := by
    intro f m n hmn
    simp only [s, ← map_sub]
    refine key m _ fun α hα => ?_
    have h1 : α ≤ bx (m * S) := (hbx _ _).2 hα
    have h2 : α ≤ bx (n * S) := (hbx _ _).2 fun i => (hα i).trans (Nat.mul_le_mul_right _ hmn)
    rw [MvPolynomial.coeff_sub, coeff_trunc', coeff_trunc', if_pos h1, if_pos h2, sub_self]
  have hL : ∀ f, ∃ L : A, ∀ m, (p : A) ^ m ∣ s m f - L := by
    intro f
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {(p : A)}) A)
      (f := fun m => s m f) (fun {m n} hmn => smodEq_of_dvd p m (hcau f m n hmn))
    exact ⟨L, fun m => dvd_of_smodEq p m (hL m)⟩
  choose L hL using hL
  have huniq : ∀ f y, (∀ m, (p : A) ^ m ∣ s m f - y) → L f = y := fun f y h =>
    eq_of_forall_dvd p fun m => by
      have := dvd_sub (h m) (hL f m)
      rwa [sub_sub_sub_cancel_left] at this
  have hpoly : ∀ P : MvPolynomial σ R, L P = MvPolynomial.aeval x P := by
    intro P
    refine huniq _ _ fun m => ?_
    simp only [s, ← map_sub]
    refine key m _ fun α hα => ?_
    rw [MvPolynomial.coeff_sub, coeff_trunc', if_pos ((hbx _ _).2 hα), MvPolynomial.coeff_coe,
      sub_self]
  have hadd : ∀ f g, L (f + g) = L f + L g := by
    intro f g
    refine huniq _ _ fun m => ?_
    have e : s m (f + g) - (L f + L g) = (s m f - L f) + (s m g - L g) := by
      simp only [s, map_add]; ring
    rw [e]
    exact dvd_add (hL f m) (hL g m)
  have hmul : ∀ f g, L (f * g) = L f * L g := by
    intro f g
    refine huniq _ _ fun m => ?_
    have e : s m (f * g) - L f * L g = (s m (f * g) - s m f * s m g) + (s m f - L f) * s m g +
        L f * (s m g - L g) := by ring
    have h1 : (p : A) ^ m ∣ s m (f * g) - s m f * s m g := by
      simp only [s, ← map_mul, ← map_sub]
      refine key m _ fun α hα => ?_
      have h1 : α ≤ bx (m * S) := (hbx _ _).2 hα
      rw [MvPolynomial.coeff_sub, coeff_trunc', if_pos h1,
        coeff_trunc'_mul_trunc'_eq_coeff_mul _ _ _ h1, sub_self]
    rw [e]
    exact dvd_add (dvd_add h1 (Dvd.dvd.mul_right (hL f m) _)) (Dvd.dvd.mul_left (hL g m) _)
  let E : MvPowerSeries σ R →ₐ[R] A :=
    { toFun := L
      map_one' := by rw [← MvPolynomial.coe_one, hpoly, map_one]
      map_mul' := hmul
      map_zero' := by rw [← MvPolynomial.coe_zero, hpoly, map_zero]
      map_add' := hadd
      commutes' := fun c => by
        rw [← c_eq_algebraMap, ← MvPolynomial.coe_C, hpoly, MvPolynomial.aeval_C] }
  refine ⟨E, fun i => ?_, fun m => ⟨Fintype.card σ * (m * S) + 1, fun f hf => ?_⟩⟩
  · show L (X i) = x i
    rw [← MvPolynomial.coe_X, hpoly, MvPolynomial.aeval_X]
  · show (p : A) ^ m ∣ L f
    have h0 : trunc' R (bx (m * S)) f = 0 := by
      ext α
      rw [coeff_trunc', MvPolynomial.coeff_zero]
      split_ifs with h
      · refine hf α ?_
        rw [Finsupp.degree_eq_sum]
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hbx _ _).1 h i
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
        omega
      · rfl
    have := hL f m
    simp only [s, h0, map_zero, zero_sub, dvd_neg] at this
    exact this
end GlobalTheory.CEval
