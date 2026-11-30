-- Prove2me | solution 1 for GlobalTheory.GLq.LabelUnique.label_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:59.967128+00:00
-- url     : https://prove2.me/submissions/6f8b0cbd-83c1-4331-8048-89f50040b44c

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeCardMulCardSupport
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIrreducibleCharpolyMemRootsBar
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
import Theorems.hex_65.hex_39.Thm_GlobalTheory_GLq_LabelUnique_exists_eq_of_sum_eq
import Theorems.hex_73.hex_62.Thm_GlobalTheory_GLq_LabelUnique_aeval_eq_zero_of_mem
import Theorems.hex_ae.hex_c0.Thm_GlobalTheory_GLq_LabelUnique_minpoly_eq_of_mem
import Theorems.hex_d3.hex_c8.Thm_GlobalTheory_GLq_LabelUnique_ne_zero_of_mem
import Theorems.hex_aa.hex_b2.Thm_GlobalTheory_GLq_LabelUnique_exists_mem
import Theorems.hex_6c.hex_a3.Thm_GlobalTheory_GLq_LabelUnique_pow_sub_one_eq_one
import Theorems.hex_64.hex_a7.Thm_GlobalTheory_GLq_LabelUnique_aeval_pow_eq_zero
import Theorems.hex_84.hex_e2.Thm_GlobalTheory_GLq_LabelUnique_thetaOf_gen_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_3c.Thm_GlobalTheory_GLm_card_proper_subfield_elements_lt
import Theorems.hex_54.hex_e0.Thm_GlobalTheory_GLm_exists_irreducible_charpoly_mem_rootsBar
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelUnique
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.LabelUnique
theorem _root_.solution (L : LabelDatum g) (hg : 5 ≤ g) (d : ℕ) (P P' : (ZMod g)[X]) (χ : Gn g d → ℂ)
    (h : IsCuspOf L P χ) (h' : IsCuspOf L P' χ) : P = P' := by
  obtain ⟨hPl, hc, hval⟩ := h
  obtain ⟨hPl', -, hval'⟩ := h'
  have hd : 0 < d := hc.1
  set m := g ^ d - 1 with hmdef
  have hgd : 5 ≤ g ^ d := le_trans hg (Nat.le_self_pow hd.ne' g)
  have hm : 1 < m := by omega
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨x, hx⟩ := exists_mem hd hPl
  obtain ⟨x', hx'⟩ := exists_mem hd hPl'
  have hx1 := pow_sub_one_eq_one hPl hx
  have hx1' := pow_sub_one_eq_one hPl' hx'
  let γ := L.gen d
  have hord : orderOf γ = m := L.gen_order d hd
  have hγm : γ ^ m = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
  have hfo : IsOfFinOrder γ := orderOf_pos_iff.mp (by rw [hord]; omega)
  have hγ0 : γ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hγm; exact zero_ne_one hγm
  have hteich : ∀ w : Formalism.CyclotomicNorms.Fbar g, w ^ m = 1 → ∀ i, L.teich (w ^ (g ^ i)) ^ m = 1 := by
    intro w hw i
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hw, one_pow, map_one]

  let B : Finset (ZMod m) := Finset.univ.filter fun k => (minpoly (ZMod g) (γ ^ k.val)).natDegree ≠ d
  have hB : 2 * d * B.card < m := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (GlobalTheory.GLm.card_proper_subfield_elements_lt g d hg hd)
    let S0 : Set (Formalism.CyclotomicNorms.Fbar g) := {z | z ≠ 0 ∧ z ^ (g ^ d) = z ∧ (minpoly (ZMod g) z).natDegree ≠ d}
    have hfin : S0.Finite := by
      refine (nthRoots m (1 : Formalism.CyclotomicNorms.Fbar g)).toFinset.finite_toSet.subset ?_
      rintro z ⟨hz0, hz, -⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [mem_nthRoots (by omega)]
      apply mul_right_cancel₀ hz0
      rw [← pow_succ, one_mul, hmdef, Nat.sub_add_cancel (by omega), hz]
    have hinj : Set.InjOn (fun k : ZMod m => γ ^ k.val) B := by
      intro a _ b _ hab
      have hab' : γ ^ a.val = γ ^ b.val := hab
      have := (hfo.pow_eq_pow_iff_modEq.1 hab')
      rw [hord] at this
      apply ZMod.val_injective
      have ha := ZMod.val_lt a
      have hb := ZMod.val_lt b
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    calc B.card = (B.image fun k : ZMod m => γ ^ k.val).card := (Finset.card_image_of_injOn hinj).symm
      _ = Set.ncard ((B.image fun k : ZMod m => γ ^ k.val : Finset _) : Set (Formalism.CyclotomicNorms.Fbar g)) :=
          (Set.ncard_coe_finset _).symm
      _ ≤ S0.ncard := by
          refine Set.ncard_le_ncard ?_ hfin
          intro z hz
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
          obtain ⟨k, hk, rfl⟩ := hz
          refine ⟨pow_ne_zero _ hγ0, ?_, (Finset.mem_filter.1 hk).2⟩
          rw [← pow_mul, mul_comm, pow_mul, show g ^ d = m + 1 by omega, pow_succ, hγm, one_mul]
      _ = _ := rfl
  have hsums : ∀ k : ZMod m, k ∉ B →
      ∑ i ∈ Finset.range d, L.teich (x ^ (g ^ i)) ^ k.val =
        ∑ i ∈ Finset.range d, L.teich (x' ^ (g ^ i)) ^ k.val := by
    intro k hk
    have hdeg : (minpoly (ZMod g) (γ ^ k.val)).natDegree = d := by
      by_contra hne; exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    obtain ⟨y, hy, hz⟩ := GlobalTheory.GLm.exists_irreducible_charpoly_mem_rootsBar g d (γ ^ k.val)
      (pow_ne_zero _ hγ0) hdeg
    have e1 := hval x hx y hy _ hz
    have e2 := hval' x' hx' y hy _ hz
    rw [e1] at e2
    have hsgn : ((-1 : ℂ) ^ (d - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have e3 := mul_left_cancel₀ hsgn e2
    have conv : ∀ w : Formalism.CyclotomicNorms.Fbar g, w ^ m = 1 → ∀ i,
        thetaOf L d w ((γ ^ k.val) ^ (g ^ i)) = L.teich (w ^ (g ^ i)) ^ k.val := by
      intro w hw i
      have hw' : L.teich w ^ m = 1 := by simpa using hteich w hw 0
      rw [← pow_mul, thetaOf_gen_pow L d hd w hw', map_pow, ← pow_mul, mul_comm]
    simp only [conv x hx1, conv x' hx1'] at e3
    exact e3
  obtain ⟨i, hi, hieq⟩ := exists_eq_of_sum_eq hm (fun i => L.teich (x ^ (g ^ i)))
    (fun i => L.teich (x' ^ (g ^ i))) (hteich x hx1) (hteich x' hx1') hd B hB hsums
  simp only [pow_zero, pow_one] at hieq
  have hxe : x' = x ^ (g ^ i) :=
    L.teich_inj _ _ (ne_zero_of_mem hPl' hx') (pow_ne_zero _ (ne_zero_of_mem hPl hx)) hieq
  have h1 : aeval x' P = 0 := by
    rw [hxe]; exact aeval_pow_eq_zero (aeval_eq_zero_of_mem hPl.1.ne_zero hx) i
  have h2 := minpoly.eq_of_irreducible_of_monic hPl.2.1 h1 hPl.1
  rw [h2, minpoly_eq_of_mem hPl' hx']
end GlobalTheory.GLq.LabelUnique
