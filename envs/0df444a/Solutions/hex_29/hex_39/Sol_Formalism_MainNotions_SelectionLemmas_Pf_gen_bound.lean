-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.gen_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:46:55.943624+00:00
-- url     : https://prove2.me/submissions/45018aba-4a94-42f4-aa31-837554fe59cf

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_ba.hex_b4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_supp_prod_bound
import Theorems.hex_26.hex_72.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vsDeg_eq
import Theorems.hex_6b.hex_2b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_card_nonW
import Theorems.hex_19.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_pos
import Theorems.hex_d6.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Q_one_le
import Theorems.hex_ec.hex_1e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_a_one_le
import Theorems.hex_84.hex_6f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_seg_bound
import Theorems.hex_24.hex_c7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_label_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (O : Type) [CommRing O] (hX : X.Hyp p K) (hC : 0 ≤ X.CLa) {P : RRing O n' (r + K)}
    (hP : P ∈ X.gen p K O) {mm : Fin n' × Fin (r + K) →₀ ℕ} (hmm : mm ∈ P.support) :
    (vsDeg mm : ℝ) ≤ 10 * (X.F.TT.card : ℝ) *
        (X.La * X.a / ((p : ℝ) * Dat.k (r := r) K) + X.a * (p : ℝ) ^ (-(X.L₁ : ℤ)) + Dat.k (r := r) K * X.Q) := by
  classical
  obtain ⟨x, hx, l, hl, rfl, hdeg⟩ := hP
  by_cases hle : l ≤ mm
  swap
  · exfalso
    apply MvPolynomial.mem_support_iff.mp hmm
    rw [MvPolynomial.coeff_mul_monomial', if_neg hle]
  have hm'' : mm - l ∈ (∏ j ∈ Finset.range X.F.J, (phSeg O K p X.F (j : ℤ)) (x j)).support := by
    have hcoef := MvPolynomial.mem_support_iff.mp hmm
    rw [MvPolynomial.coeff_mul_monomial', if_pos hle, mul_one] at hcoef
    exact MvPolynomial.mem_support_iff.mpr hcoef
  have hadd : vsDeg mm = vsDeg (mm - l) + vsDeg l := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [vsDeg_eq, vsDeg_eq, vsDeg_eq, map_add]
  unfold RRdeg Dat.d at hdeg
  rw [MvPolynomial.mem_restrictSupport_iff] at hdeg
  have hrow := hdeg (Finset.mem_coe.mpr hmm)
  simp only [Set.mem_setOf_eq] at hrow
  have h0 : ∀ t, t ∉ X.F.TT → ∀ c, l (t, c) = 0 := by
    intro t ht c
    have h1 : ∑ c, mm (t, c) = 0 := by
      have := hrow t
      simpa [ht] using this
    have h2 : mm (t, c) = 0 := (Finset.sum_eq_zero_iff.mp h1) c (Finset.mem_univ _)
    have h3 : l (t, c) ≤ mm (t, c) := (Finsupp.le_def.mp hle) (t, c)
    omega
  have hL := label_bound hX l hl h0
  have hT : (0:ℝ) ≤ X.F.TT.card := Nat.cast_nonneg _
  have ha := a_one_le hX
  have hp' : (0:ℝ) < p := by exact_mod_cast hX.prime.pos
  have hk := k_pos K (NeZero.pos r)
  have hLa : 0 ≤ X.La := by
    unfold Dat.La
    have : 0 ≤ Real.log X.a := Real.log_nonneg ha
    exact mul_nonneg (mul_nonneg hC (by positivity)) this
  have hA : 0 ≤ X.La * X.a / (↑p * Dat.k (r := r) K) :=
    div_nonneg (mul_nonneg hLa (by linarith)) (mul_pos hp' hk).le
  have hPq : 0 ≤ X.a * (p:ℝ) ^ (-(X.L₁ : ℤ)) := mul_nonneg (by linarith) (by positivity)
  have hC' : 0 ≤ Dat.k (r := r) K * X.Q := mul_nonneg hk.le (le_trans zero_le_one (Q_one_le hX))
  have hB1 : 0 ≤ B1 X p K := by
    unfold B1
    exact add_nonneg hA (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
  have hprod := supp_prod_bound (Finsupp.linearCombination ℕ (wtVS (n' := n') (r := r) (K := K))).toAddMonoidHom
    (Finset.range X.F.J) (fun j : ℕ => (phSeg O K p X.F (j : ℤ)) (x j))
    (fun j : ℕ => ((nonW X.F (j : ℤ)).card : ℝ) * B1 X p K) (fun j _ m hm => by
      have := seg_bound O hX (j : ℤ) (hx j) hm
      rw [vsDeg_eq] at this
      exact this) (mm - l) hm''
  have hsumc := sum_card_nonW hX.valid
  have hsumc' : (∑ j ∈ Finset.range X.F.J, ((nonW X.F (j : ℤ)).card : ℝ)) ≤ X.F.TT.card := by
    exact_mod_cast hsumc
  have hQ' : (vsDeg (mm - l) : ℝ) ≤ X.F.TT.card * B1 X p K := by
    rw [vsDeg_eq]
    refine le_trans hprod ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsumc' hB1
  have hB1' : B1 X p K = X.La * X.a / (↑p * Dat.k (r := r) K) + 10 * X.a * (p:ℝ) ^ (-(X.L₁ : ℤ)) := rfl
  rw [hB1'] at hQ'
  rw [hadd, Nat.cast_add]
  nlinarith [mul_nonneg hT hA, mul_nonneg hT hC', mul_nonneg hT hPq, hQ', hL]
end Formalism.MainNotions.SelectionLemmas.Pf
