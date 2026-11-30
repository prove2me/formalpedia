-- Prove2me | solution 1 for GlobalTheory.HarmRowDegree.sum_row_degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:22.890141+00:00
-- url     : https://prove2.me/submissions/8310edb5-938b-43b9-a772-85874b1f95ff

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimir
import Theorems.hex_47.hex_e8.Thm_GlobalTheory_HarmRowDegree_sum_pad
import Theorems.hex_71.hex_11.Thm_GlobalTheory_HarmRowDegree_sum_pad_rev
import Theorems.hex_b0.hex_73.Thm_P2M_GlobalTheory_HarmRowDegree_sum_filter_pad__950813fcc1f4
import Theorems.hex_8d.hex_f7.Thm_P2M_GlobalTheory_HarmRowDegree_sum_filter_pad_rev__3adfe854f838
import Theorems.hex_39.hex_2a.Thm_GlobalTheory_HarmRowDegree_casimir_value_pad
import Theorems.hex_70.hex_6f.Thm_GlobalTheory_HarmRowDegree_row_degree_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fc.hex_a2.Thm_GlobalTheory_Capelli_casimir_mixedOp
import Theorems.hex_36.hex_80.Thm_GlobalTheory_Capelli_mixedOp_lie
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
import Theorems.hex_b9.hex_04.Thm_GlobalTheory_Harm_HighestUnique_casimir_rows
import Theorems.hex_0a.hex_e6.Thm_GlobalTheory_Harm_HighestUnique_weight_of_mem_support
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_Harm_antitone_mixedWeight
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_Harm_casimir_value_strict
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_Harm_mixedWeight_apply
import Theorems.hex_e3.hex_5f.Thm_GlobalTheory_JointHarm_rowOp_eq_smul_iff
import Theorems.hex_3d.hex_e2.Thm_GlobalTheory_casimir_on_highest
import Theorems.hex_c1.hex_7d.Thm_GlobalTheory_column_degree_le
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_rowAdd_invariant_iff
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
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
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
namespace GlobalTheory.HarmRowDegree
theorem _root_.solution : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (k l n : ℕ) (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ), Function.Injective z → Function.Injective y → (∀ u w, z u ≠ y w) → ∀ (P : MvPolynomial σ ℂ) (a : Fin k → ℕ) (b : Fin l → ℕ) (κ : Fin n → ℤ), P ≠ 0 → Antitone a → Antitone b → Antitone κ → (∀ i j, i < j → rowOp ℂ z i j P = 0) → (∀ i, rowOp ℂ z i i P = (a i : ℂ) • P) → (∀ i j, i < j → rowOp ℂ y i j P = 0) → (∀ i, rowOp ℂ y i i P = (b i : ℂ) • P) → (∀ i j, ∑ t, pderiv (z (i, t)) (pderiv (y (j, t)) P) = 0) → (∀ i j, i < j → mixedOp ℂ z y i j P = 0) → (∀ t, mixedOp ℂ z y t t P = (κ t : ℂ) • P) → ∑ i, (a i : ℤ) = ∑ t, max (κ t) 0 := by
  intro σ _ _ k l n z y hz hy hzy P a b κ hP ha hb hκ hzu hzd hyu hyd hharm hup hwt
  have hrz : ∀ i, ∀ m ∈ P.support, ∑ t, m (z (i, t)) = a i := fun i m hm => by
    have := (rowOp_eq_smul_iff z i P (a i : ℂ)).mp (hzd i) m hm
    exact_mod_cast this
  have hry : ∀ i, ∀ m ∈ P.support, ∑ t, m (y (i, t)) = b i := fun i m hm => by
    have := (rowOp_eq_smul_iff y i P (b i : ℂ)).mp (hyd i) m hm
    exact_mod_cast this
  have hiz : ∀ i j : Fin k, i < j → ∀ t : ℂ,
      bind₁ (fun s => X s + ∑ t', if s = z (j, t') then C t * X (z (i, t')) else 0) P = P := by
    intro i j hij
    have hw : Function.Injective fun t : Fin n => z (j, t) := fun t t' h => by
      simpa using hz h
    have huw : ∀ t t' : Fin n, z (i, t) ≠ z (j, t') := fun t t' h => by
      have := hz h
      simp only [Prod.mk.injEq] at this
      exact (ne_of_lt hij) this.1
    have := (rowAdd_invariant_iff (K := ℂ) (fun t => z (i, t)) (fun t => z (j, t)) hw huw P).out 1 2
    exact this.mpr ((rowOp_apply z i j P).symm.trans (hzu i j hij))
  have hiy : ∀ i j : Fin l, i < j → ∀ t : ℂ,
      bind₁ (fun s => X s + ∑ t', if s = y (j, t') then C t * X (y (i, t')) else 0) P = P := by
    intro i j hij
    have hw : Function.Injective fun t : Fin n => y (j, t) := fun t t' h => by
      simpa using hy h
    have huw : ∀ t t' : Fin n, y (i, t) ≠ y (j, t') := fun t t' h => by
      have := hy h
      simp only [Prod.mk.injEq] at this
      exact (ne_of_lt hij) this.1
    have := (rowAdd_invariant_iff (K := ℂ) (fun t => y (i, t)) (fun t => y (j, t)) hw huw P).out 1 2
    exact this.mpr ((rowOp_apply y i j P).symm.trans (hyu i j hij))
  have ha0 : ∀ i : Fin k, n ≤ i → a i = 0 := row_degree_eq_zero z hz hP a hrz hiz
  have hb0 : ∀ i : Fin l, n ≤ i → b i = 0 := row_degree_eq_zero y hy hP b hry hiy
  have hC1 := casimir_on_highest (mixedOp ℂ z y) (mixedOp_lie z hz y hy hzy) P κ hup hwt
  have hC2 := casimir_mixedOp z hz y hy hzy P
  have hcross : ∑ i, ∑ j, (∑ t, X (z (i, t)) * X (y (j, t))) *
      ∑ t, pderiv (z (i, t)) (pderiv (y (j, t)) P) = (0 : MvPolynomial σ ℂ) := by
    simp [hharm]
  rw [casimir_rows z hz a hrz hiz, casimir_rows y hy b hry hiy, hcross, smul_zero, sub_zero,
    ← add_smul] at hC2
  have hCint : ∑ i, κ i * (κ i + n - 1 - 2 * (i : ℕ)) =
      (∑ i : Fin k, (a i : ℤ) * (a i + k - 1 - 2 * (i : ℕ)) + ((n : ℤ) - k) * ∑ i, (a i : ℤ)) +
      (∑ i : Fin l, (b i : ℤ) * (b i + l - 1 - 2 * (i : ℕ)) + ((n : ℤ) - l) * ∑ i, (b i : ℤ)) := by
    have := smul_left_injective ℂ hP (hC1.symm.trans hC2)
    exact_mod_cast this
  have hpad := casimir_value_pad a b ha0 hb0
  have hpair : 0 ≤ ∑ t : Fin n, (if h : (t : ℕ) < k then (a ⟨t, h⟩ : ℤ) else 0) * (if h : n - 1 - (t : ℕ) < l then (b ⟨n - 1 - t, h⟩ : ℤ) else 0) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (by split_ifs <;> simp) (by split_ifs <;> simp)
  obtain ⟨m, hm⟩ : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => hP (MvPolynomial.support_eq_empty.mp h)
  have hw : ∀ t, ∑ j, (m (z (j, t)) : ℤ) - ∑ j, (m (y (j, t)) : ℤ) = κ t := fun t => weight_of_mem_support z y (hwt t) hm
  have hzs : ∑ t, ∑ j, (m (z (j, t)) : ℤ) = ∑ i, (a i : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hrz i m hm
  have hys : ∑ t, ∑ j, (m (y (j, t)) : ℤ) = ∑ i, (b i : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hry i m hm
  have hcard : ∀ i : ℕ, (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)).card = min n i := by
    intro i
    have e : (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)).map Fin.valEmbedding = Finset.range (min n i) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.isLt, ht⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨j, h1⟩, h2, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, e, Finset.card_range]
  have hcard' : ∀ i : ℕ, (Finset.univ.filter (fun t : Fin n => ¬ (t : ℕ) < i)).card = n - i := by
    intro i
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun t : Fin n => (t : ℕ) < i)
    rw [hcard i, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hb0' : ∀ j : Fin l, n ≤ j → (b j : ℤ) = 0 := fun j hj => by simp [hb0 j hj]
  have ha0' : ∀ j : Fin k, n ≤ j → (a j : ℤ) = 0 := fun j hj => by simp [ha0 j hj]
  have hle : ∀ i : ℕ, ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), κ t ≤ ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), mixedWeight n a b t := by
    intro i
    have f1 : ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), κ t = ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), ∑ j, (m (z (j, t)) : ℤ) - ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), ∑ j, (m (y (j, t)) : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => (hw t).symm
    have f2 : ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), ∑ j, (m (z (j, t)) : ℤ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < min n i), (a j : ℤ) := by
      have h := column_degree_le z hz P a hrz hiz (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)) m hm
      rw [hcard i] at h
      rw [Finset.sum_comm]
      exact_mod_cast h
    have f3 : ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), ∑ j, (m (y (j, t)) : ℤ) + ∑ t ∈ (Finset.univ.filter (fun t : Fin n => ¬ (t : ℕ) < i)), ∑ j, (m (y (j, t)) : ℤ) = ∑ j, (b j : ℤ) := by
      rw [Finset.sum_filter_add_sum_filter_not, hys]
    have f4 : ∑ t ∈ (Finset.univ.filter (fun t : Fin n => ¬ (t : ℕ) < i)), ∑ j, (m (y (j, t)) : ℤ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin l => (j : ℕ) < n - i), (b j : ℤ) := by
      have h := column_degree_le y hy P b hry hiy (Finset.univ.filter (fun t : Fin n => ¬ (t : ℕ) < i)) m hm
      rw [hcard' i] at h
      rw [Finset.sum_comm]
      exact_mod_cast h
    have f5 : ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), mixedWeight n a b t = ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), (if h : (t : ℕ) < k then (a ⟨t, h⟩ : ℤ) else 0) - ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), (if h : n - 1 - (t : ℕ) < l then (b ⟨n - 1 - t, h⟩ : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => mixedWeight_apply n a b t
    have f6 := sum_filter_pad' a ha0 i
    have f7 : ∑ t ∈ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < i)), (if h : n - 1 - (t : ℕ) < l then (b ⟨n - 1 - t, h⟩ : ℤ) else 0) + ∑ t ∈ (Finset.univ.filter (fun t : Fin n => ¬ (t : ℕ) < i)), (if h : n - 1 - (t : ℕ) < l then (b ⟨n - 1 - t, h⟩ : ℤ) else 0) = ∑ j, (b j : ℤ) := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact sum_pad_rev (fun j => (b j : ℤ)) hb0'
    have f8 := sum_filter_pad_rev' b hb0 i
    linarith
  have hsum : ∑ t, κ t = ∑ t, mixedWeight n a b t := by
    have e1 : ∑ t, κ t = ∑ i, (a i : ℤ) - ∑ j, (b j : ℤ) := by
      rw [← hzs, ← hys, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => (hw t).symm
    have e2 : ∑ t, mixedWeight n a b t = ∑ t : Fin n, (if h : (t : ℕ) < k then (a ⟨t, h⟩ : ℤ) else 0) - ∑ t : Fin n, (if h : n - 1 - (t : ℕ) < l then (b ⟨n - 1 - t, h⟩ : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => mixedWeight_apply n a b t
    rw [e1, e2, sum_pad (fun j => (a j : ℤ)) ha0', sum_pad_rev (fun j => (b j : ℤ)) hb0']
  have hCle : ∑ t, mixedWeight n a b t * (mixedWeight n a b t + n - 1 - 2 * (t : ℕ)) ≤
      ∑ t, κ t * (κ t + n - 1 - 2 * (t : ℕ)) := by
    linarith
  have hκμ : κ = mixedWeight n a b :=
    casimir_value_strict κ (mixedWeight n a b) hκ (antitone_mixedWeight n ha hb) hle hsum hCle
  subst hκμ
  have hpair0 : ∑ t : Fin n, (if h : (t : ℕ) < k then (a ⟨t, h⟩ : ℤ) else 0) * (if h : n - 1 - (t : ℕ) < l then (b ⟨n - 1 - t, h⟩ : ℤ) else 0) = 0 := by linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
    mul_nonneg (by split_ifs <;> simp) (by split_ifs <;> simp))).mp hpair0
  rw [← sum_pad (fun j => (a j : ℤ)) ha0']
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [mixedWeight_apply]
  have hA : 0 ≤ (if h : (t : ℕ) < k then (a ⟨t, h⟩ : ℤ) else 0) := by split_ifs <;> simp
  have hB : 0 ≤ (if h : n - 1 - (t : ℕ) < l then (b ⟨n - 1 - t, h⟩ : ℤ) else 0) := by split_ifs <;> simp
  rcases mul_eq_zero.mp (hterm t ht) with h | h
  · rw [h, zero_sub, max_eq_right (by linarith)]
  · rw [h, sub_zero, max_eq_left hA]
end GlobalTheory.HarmRowDegree
