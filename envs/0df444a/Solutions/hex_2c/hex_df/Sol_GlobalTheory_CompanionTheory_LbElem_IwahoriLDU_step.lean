-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:45:31.468134+00:00
-- url     : https://prove2.me/submissions/25a41d22-2be3-4913-bab5-ba1d8e45aa50

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
import Theorems.hex_f1.hex_ea.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_pow_unif_le_one
import Theorems.hex_ab.hex_43.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_add_col_mul
import Theorems.hex_fe.hex_60.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mul_add_row
import Theorems.hex_d0.hex_39.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_diag_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_stdBlocks_ones
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (stdBlocks_ones)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
theorem _root_.solution {N m : ℕ} {K : Fin N → Subgroup kˣ} (hK : KHyp k N m K) {H : Matrix (Fin N) (Fin N) k}
    (p : Fin N) (hQ : Red K m p H) :
    ∃ L H' U : Matrix (Fin N) (Fin N) k, Uni (fun i j => i < j) m L ∧ Uni (fun i j => j < i) m U ∧
      Red K m (p + 1) H' ∧ H = L * H' * U := by
  obtain ⟨x0, hx0, hd⟩ := hQ.1 p
  have hv : valuation k (H p p) = 1 := by
    rw [hd]
    exact hK.2.2.1 p x0 hx0
  have hd0 : H p p ≠ 0 := by
    rw [hd]
    exact x0.ne_zero
  obtain ⟨c, hc⟩ : ∃ c : Fin N → k, c = fun i => if p < i then H i p / H p p else 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin N → k, w = fun j => if p < j then H p j / H p p else 0 := ⟨_, rfl⟩
  have hc0 : ∀ i, ¬ p < i → c i = 0 := fun i h => by simp [hc, h]
  have hw0 : ∀ i, ¬ p < i → w i = 0 := fun i h => by simp [hw, h]
  have hcp : c p = 0 := hc0 p (lt_irrefl p)
  have hwp : w p = 0 := hw0 p (lt_irrefl p)
  have hcv : ∀ i, valuation k (c i) ≤ uniformizer k ^ m := by
    intro i
    by_cases h : p < i
    · simp only [hc, if_pos h]
      rw [map_div₀, hv, div_one]
      exact hQ.2.1 _ _ h.ne'
    · rw [hc0 i h, map_zero]
      exact zero_le'
  have hwv : ∀ i, valuation k (w i) ≤ uniformizer k ^ m := by
    intro i
    by_cases h : p < i
    · simp only [hw, if_pos h]
      rw [map_div₀, hv, div_one]
      exact hQ.2.1 _ _ h.ne
    · rw [hw0 i h, map_zero]
      exact zero_le'
  have hcH : ∀ i, i ≠ p → H i p = c i * H p p := by
    intro i hi
    by_cases h : p < i
    · simp only [hc, if_pos h]
      field_simp
    · rw [hc0 i h, zero_mul]
      exact hQ.2.2 i p hi (Or.inl (Fin.lt_def.1 (lt_of_le_of_ne (not_lt.1 h) hi)))
  have hwH : ∀ j, j ≠ p → H p j = H p p * w j := by
    intro j hj
    by_cases h : p < j
    · simp only [hw, if_pos h]
      field_simp
    · rw [hw0 j h, mul_zero]
      exact hQ.2.2 p j hj.symm (Or.inr (Fin.lt_def.1 (lt_of_le_of_ne (not_lt.1 h) hj)))
  have htv : ∀ i j, valuation k (c i * H p p * w j) ≤ uniformizer k ^ (2 * m) := by
    intro i j
    rw [map_mul, map_mul, hv, mul_one, two_mul, pow_add]
    exact mul_le_mul' (hcv i) (hwv j)
  have hle : uniformizer k ^ (2 * m) ≤ uniformizer k ^ m := by
    rw [two_mul, pow_add]
    calc uniformizer k ^ m * uniformizer k ^ m ≤ uniformizer k ^ m * 1 :=
          mul_le_mul' le_rfl (pow_unif_le_one m)
      _ = uniformizer k ^ m := mul_one _
  obtain ⟨H', hH'⟩ : ∃ H' : Matrix (Fin N) (Fin N) k, H' = Matrix.of fun i j =>
      if i = p then (if j = p then H p p else 0) else
        if j = p then 0 else H i j - c i * H p p * w j := ⟨_, rfl⟩
  have h1 : H' p p = H p p := by simp [hH']
  have h2 : ∀ j, j ≠ p → H' p j = 0 := fun j hj => by simp [hH', hj]
  have h3 : ∀ i, i ≠ p → H' i p = 0 := fun i hi => by simp [hH', hi]
  have h4 : ∀ i j, i ≠ p → j ≠ p → H' i j = H i j - c i * H p p * w j :=
    fun i j hi hj => by simp [hH', hi, hj]
  refine ⟨1 + Matrix.of fun i j => if j = p then c i else 0, H',
    1 + Matrix.of fun i j => if i = p then w j else 0, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne, Matrix.of_apply, zero_add]
    split_ifs with h
    · subst h
      exact hc0 i (fun h' => lt_irrefl _ (h'.trans hij))
    · rfl
  · intro i
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
    split_ifs with h
    · rw [h, hcp, add_zero]
    · rw [add_zero]
  · intro i j hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.of_apply, zero_add]
    split_ifs with h
    · exact hcv i
    · rw [map_zero]
      exact zero_le'
  · intro i j hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne', Matrix.of_apply, zero_add]
    split_ifs with h
    · subst h
      exact hw0 j (fun h' => lt_irrefl _ (h'.trans hij))
    · rfl
  · intro i
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
    split_ifs with h
    · rw [h, hwp, add_zero]
    · rw [add_zero]
  · intro i j hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.of_apply, zero_add]
    split_ifs with h
    · exact hwv j
    · rw [map_zero]
      exact zero_le'
  · intro i
    by_cases hi : i = p
    · subst hi
      rw [h1]
      exact hQ.1 i
    · obtain ⟨x, hx, hxe⟩ := hQ.1 i
      rw [h4 i i hi hi, hxe]
      exact diag_step hK i hx (htv i i)
  · intro i j hij
    by_cases hi : i = p
    · subst hi
      rw [h2 j hij.symm, map_zero]
      exact zero_le'
    by_cases hj : j = p
    · subst hj
      rw [h3 i hi, map_zero]
      exact zero_le'
    rw [h4 i j hi hj]
    exact Valuation.map_sub_le _ (hQ.2.1 i j hij) ((htv i j).trans hle)
  · intro i j hij hr
    by_cases hi : i = p
    · subst hi
      have hj : j ≠ i := hij.symm
      exact h2 j hj
    by_cases hj : j = p
    · subst hj
      exact h3 i hi
    have hip : (i : ℕ) ≠ p := fun e => hi (Fin.ext e)
    have hjp : (j : ℕ) ≠ p := fun e => hj (Fin.ext e)
    rw [h4 i j hi hj]
    rcases hr with hr | hr
    · have hr' : (i : ℕ) < p := by omega
      rw [hQ.2.2 i j hij (Or.inl hr'), hc0 i (fun h => by have := Fin.lt_def.1 h; omega)]
      ring
    · have hr' : (j : ℕ) < p := by omega
      rw [hQ.2.2 i j hij (Or.inr hr'), hw0 j (fun h => by have := Fin.lt_def.1 h; omega)]
      ring
  · ext i j
    rw [mul_add_row, add_col_mul, add_col_mul]
    by_cases hi : i = p
    · subst hi
      by_cases hj : j = i
      · subst hj
        rw [h1, hcp, hwp]
        ring
      · rw [h2 j hj, h1, hcp, hwH j hj]
        ring
    · by_cases hj : j = p
      · subst hj
        rw [h3 i hi, h1, hwp, hcH i hi]
        ring
      · rw [h4 i j hi hj, h2 j hj, h3 i hi, h1]
        ring
end GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
